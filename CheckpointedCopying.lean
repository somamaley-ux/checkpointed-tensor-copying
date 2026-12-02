import Std

/-! Exact finite accounting for dyadic checkpoint copying.
A grid position is a natural number, and a capacity is an integer number of bits.
The cut-demand hypothesis is explicit. No analytic or tensor theorem is postulated. -/
namespace CheckpointedCopying

/-- Sum of loads on the unit boundaries numbered `a, ..., a + len - 1`. -/
def interval (f : Nat → Nat) (a : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => f a + interval f (a+1) k

theorem interval_snoc (f : Nat → Nat) (a k : Nat) :
    interval f a (k+1) = interval f a k + f (a+k) := by
  induction k generalizing a with
  | zero => simp [interval]
  | succ k ih =>
    change f a + interval f (a+1) (k+1) = (f a + interval f (a+1) k) + f (a+(k+1))
    rw [ih]
    simp [Nat.add_comm, Nat.add_left_comm]

theorem interval_append (f : Nat → Nat) (a m n : Nat) :
    interval f a (m+n) = interval f a m + interval f (a+m) n := by
  induction m generalizing a with
  | zero => simp [interval]
  | succ m ih =>
    rw [Nat.succ_add]
    change f a + interval f (a+1) (m+n) = (f a + interval f (a+1) m) + interval f (a+(m+1)) n
    rw [ih]
    simp [Nat.add_comm, Nat.add_left_comm]

theorem interval_sum (f g : Nat → Nat) (a k : Nat) :
    interval (fun j => f j + g j) a k = interval f a k + interval g a k := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    simp only [interval, ih]
    omega

/-- Ordered endpoints represent an undirected paid wire with integer bit capacity. -/
structure Wire where
  lo : Nat
  hi : Nat
  cap : Nat
  ordered : lo ≤ hi

def Wire.unitLoad (e : Wire) (t : Nat) : Nat :=
  if e.lo ≤ t ∧ t < e.hi then e.cap else 0

def Wire.prefix (e : Wire) (t : Nat) : Nat := (min t e.hi - e.lo) * e.cap

theorem Wire.prefix_step (e : Wire) (t : Nat) :
    e.prefix (t+1) = e.prefix t + e.unitLoad t := by
  unfold Wire.prefix unitLoad
  split
  · rename_i h
    have hdiff : min (t+1) e.hi - e.lo = (min t e.hi - e.lo) + 1 := by omega
    rw [hdiff, Nat.add_mul]
    simp
  · rename_i h
    have hdiff : min (t+1) e.hi - e.lo = min t e.hi - e.lo := by omega
    simp [hdiff]

theorem Wire.coarea (e : Wire) (a k : Nat) :
    e.prefix a + interval e.unitLoad a k = e.prefix (a+k) := by
  induction k with
  | zero => simp [interval]
  | succ k ih =>
    rw [interval_snoc, ← Nat.add_assoc, ih, ← e.prefix_step]
    rfl

def Wire.cost (e : Wire) : Nat := (e.hi-e.lo)*e.cap

theorem Wire.interval_le_cost (e : Wire) (a k : Nat) :
    interval e.unitLoad a k ≤ e.cost := by
  have h := e.coarea a k
  have bound : e.prefix (a+k) ≤ e.cost :=
    Nat.mul_le_mul_right _ (Nat.sub_le_sub_right (Nat.min_le_right _ _) _)
  omega

/-- The ball of grid vertices strictly after l and through r has two boundary cuts. -/
def inside (l r p : Nat) : Prop := l < p ∧ p ≤ r

instance (l r p : Nat) : Decidable (inside l r p) := by unfold inside; infer_instance

def Wire.ballLoad (e : Wire) (l r : Nat) : Nat :=
  if (inside l r e.lo ∧ ¬inside l r e.hi) ∨ (¬inside l r e.lo ∧ inside l r e.hi)
  then e.cap else 0

theorem Wire.ball_le_two_boundaries (e : Wire) (l r : Nat) :
    e.ballLoad l r ≤ e.unitLoad l + e.unitLoad r := by
  have h := e.ordered
  unfold ballLoad unitLoad inside
  split <;> split <;> split <;> omega

def networkLoad (edges : List Wire) (t : Nat) : Nat :=
  (edges.map (fun e => e.unitLoad t)).sum

def ballCapacity (edges : List Wire) (l r : Nat) : Nat :=
  (edges.map (fun e => e.ballLoad l r)).sum

def gross (edges : List Wire) : Nat := (edges.map Wire.cost).sum

theorem network_ball_bound (edges : List Wire) (l r : Nat) :
    ballCapacity edges l r ≤ networkLoad edges l + networkLoad edges r := by
  induction edges with
  | nil => simp [networkLoad, ballCapacity]
  | cons e es ih =>
    have h := e.ball_le_two_boundaries l r
    simp only [ballCapacity, networkLoad, List.map_cons, List.sum_cons] at *
    omega

theorem network_interval_le_gross (edges : List Wire) (a k : Nat) :
    interval (networkLoad edges) a k ≤ gross edges := by
  induction edges with
  | nil =>
    have hz : ∀ j k, interval (fun _ => 0) j k = 0 := by
      intro j k
      induction k generalizing j with
      | zero => rfl
      | succ k ih => simp [interval, ih]
    change interval (fun _ => 0) a k ≤ 0
    rw [hz]
    exact Nat.le_refl _
  | cons e es ih =>
    change interval (fun t => e.unitLoad t + networkLoad es t) a k ≤ e.cost + gross es
    rw [interval_sum]
    exact Nat.add_le_add (e.interval_le_cost a k) ih

theorem mirror_lower (f : Nat → Nat) (a r n : Nat)
    (h : ∀ j < r, n ≤ f (a+j) + f (a+2*r-1-j)) :
    r*n ≤ interval f a (2*r) := by
  induction r generalizing a with
  | zero => simp [interval]
  | succ r ih =>
    have outer := h 0 (by omega)
    have inner : ∀ j < r, n ≤ f ((a+1)+j) + f ((a+1)+2*r-1-j) := by
      intro j hj
      have ht := h (j+1) (by omega)
      have e₁ : a+(j+1) = (a+1)+j := by omega
      have e₂ : a+2*(r+1)-1-(j+1) = (a+1)+2*r-1-j := by omega
      simpa only [e₁, e₂] using ht
    have hi := ih (a+1) inner
    rw [show 2*(r+1) = (2*r+1)+1 by omega]
    change (r+1)*n ≤ f a + interval f (a+1) (2*r+1)
    rw [interval_snoc, Nat.add_mul, Nat.one_mul]
    have ee : a+2*(r+1)-1-0 = a+1+2*r := by omega
    simp only [Nat.add_zero, ee] at outer
    omega

/-- Every nested ball around each new midpoint has the demanded capacity.
All grid edges, including edges spanning several old holders, enter the same bill. -/
theorem checkpoint_cut_lower (edges : List Wire) (a gaps radius n : Nat)
    (h : ∀ g < gaps, ∀ j < radius,
        n ≤ ballCapacity edges (a+g*(2*radius)+j) (a+g*(2*radius)+2*radius-1-j)) :
    gaps*(radius*n) ≤ gross edges := by
  let f := networkLoad edges
  have main : ∀ m ≤ gaps, m*(radius*n) ≤ interval f a (m*(2*radius)) := by
    intro m hm
    induction m with
    | zero => simp [interval]
    | succ m ih =>
      have prev := ih (by omega)
      have seg := mirror_lower f (a+m*(2*radius)) radius n (by
        intro j hj
        exact Nat.le_trans (h m (by omega) j hj) (network_ball_bound edges _ _))
      rw [Nat.succ_mul, Nat.succ_mul, interval_append]
      exact Nat.add_le_add prev seg
  exact Nat.le_trans (main gaps (by omega)) (network_interval_le_gross edges _ _)

/-- Each paired-boundary cut contains the designated midpoint and excludes both old endpoints. -/
theorem midpoint_separation (a radius j : Nat) (hj : j < radius) :
    inside (a+j) (a+2*radius-1-j) (a+radius) ∧
    ¬inside (a+j) (a+2*radius-1-j) a ∧
    ¬inside (a+j) (a+2*radius-1-j) (a+2*radius) := by
  unfold inside
  omega

/-- An edge from the old left endpoint to the new midpoint. -/
def spoke (a radius n : Nat) : Wire := ⟨a, a+radius, n, by omega⟩

theorem spoke_ball (a radius j n : Nat) (hj : j < radius) :
    (spoke a radius n).ballLoad (a+j) (a+2*radius-1-j) = n := by
  have hs := midpoint_separation a radius j hj
  simp [Wire.ballLoad, spoke, hs.1, hs.2.1]

def directEdges (a radius n : Nat) : Nat → List Wire
  | 0 => []
  | g+1 => spoke (a+g*(2*radius)) radius n :: directEdges a radius n g

theorem directEdges_price (a gaps radius n : Nat) :
    gross (directEdges a radius n gaps) = gaps*(radius*n) := by
  induction gaps with
  | zero => simp [directEdges, gross]
  | succ m ih =>
    change ((a+m*(2*radius)+radius)-(a+m*(2*radius)))*n +
      gross (directEdges a radius n m) = (m+1)*(radius*n)
    rw [ih, Nat.add_sub_cancel_left, Nat.succ_mul]
    exact Nat.add_comm _ _

theorem directEdges_feasible (a gaps radius n : Nat) :
    ∀ g < gaps, ∀ j < radius,
      n ≤ ballCapacity (directEdges a radius n gaps)
        (a+g*(2*radius)+j) (a+g*(2*radius)+2*radius-1-j) := by
  induction gaps with
  | zero => intro g hg; omega
  | succ m ih =>
    intro g hg j hj
    change n ≤ (spoke (a+m*(2*radius)) radius n).ballLoad _ _ +
      ballCapacity (directEdges a radius n m) _ _
    by_cases he : g = m
    · subst g
      rw [spoke_ball _ _ _ _ hj]
      omega
    · have h := ih g (by omega) j hj
      omega

/-- The canonical network minimizes gross cost among all finite grid networks
satisfying the displayed midpoint cut obligations. -/
theorem directEdges_optimal (edges : List Wire) (a gaps radius n : Nat)
    (h : ∀ g < gaps, ∀ j < radius,
      n ≤ ballCapacity edges (a+g*(2*radius)+j) (a+g*(2*radius)+2*radius-1-j)) :
    gross (directEdges a radius n gaps) ≤ gross edges := by
  rw [directEdges_price]
  exact checkpoint_cut_lower edges a gaps radius n h

/-- Buy each old-to-midpoint edge in the current grid independently. -/
def directCost (gaps radius n : Nat) : Nat :=
  (List.replicate gaps (radius*n)).sum

theorem directCost_eq (gaps radius n : Nat) : directCost gaps radius n = gaps*(radius*n) := by
  induction gaps with
  | zero => simp [directCost]
  | succ m ih =>
    change radius*n + directCost m radius n = (m+1)*(radius*n)
    rw [ih, Nat.succ_mul, Nat.add_comm]

/-- Prices use grid-length units of 1/2^(i+1). -/
theorem dyadic_stage_twice (i n : Nat) :
    2 * directCost (2^i) 1 n = 2^(i+1) * n := by
  rw [directCost_eq, Nat.one_mul, Nat.pow_succ]
  ac_rfl

/-- Doubling the mesh resolution doubles all past charges in the new units. -/
def cumulative (n : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => 2 * cumulative n i + directCost (2^i) 1 n

theorem dyadic_total_twice (k n : Nat) :
    2 * cumulative n k = k * n * 2^k := by
  induction k with
  | zero => simp [cumulative]
  | succ k ih =>
    rw [cumulative, Nat.mul_add, ih, dyadic_stage_twice, Nat.pow_succ, Nat.succ_mul]
    grind

/-- Costs on successive meshes are normalized into the last mesh's units. -/
def accumulatedBill (charge : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => 2 * accumulatedBill charge i + charge i

theorem accumulatedBill_mono (f g : Nat → Nat) (k : Nat)
    (h : ∀ i < k, f i ≤ g i) : accumulatedBill f k ≤ accumulatedBill g k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    exact Nat.add_le_add (Nat.mul_le_mul_left 2 (ih (fun i hi => h i (by omega))))
      (h k (by omega))

theorem accumulated_direct (r n k : Nat) :
    accumulatedBill (fun i => directCost (2^i) r n) k = r * cumulative n k := by
  induction k with
  | zero => simp [accumulatedBill, cumulative]
  | succ k ih =>
    rw [accumulatedBill, ih, cumulative, Nat.mul_add, directCost_eq, directCost_eq, Nat.one_mul]
    congr 1 <;> ac_rfl

/-- For every sequence of fresh stage networks on successively doubled meshes,
the cut obligations force the normalized k-stage bill. The refinement r places
arbitrarily many integral relay positions in a half-gap. -/
theorem dyadic_network_total_lower (nets : Nat → List Wire) (a r n k : Nat)
    (h : ∀ i < k, ∀ g < 2^i, ∀ j < r,
      n ≤ ballCapacity (nets i) (a+g*(2*r)+j) (a+g*(2*r)+2*r-1-j)) :
    r * (k*n*2^k) ≤ 2 * accumulatedBill (fun i => gross (nets i)) k := by
  have hp : ∀ i < k, directCost (2^i) r n ≤ gross (nets i) := by
    intro i hi
    rw [directCost_eq]
    exact checkpoint_cut_lower (nets i) a (2^i) r n (h i hi)
  have hm := accumulatedBill_mono _ _ k hp
  rw [accumulated_direct] at hm
  rw [← dyadic_total_twice, ← Nat.mul_left_comm]
  exact Nat.mul_le_mul_left 2 hm

/-- The sequence of canonical actual networks achieves the normalized lower bound. -/
theorem dyadic_network_total_achieved (a r n k : Nat) :
    2 * accumulatedBill (fun i => gross (directEdges a r n (2^i))) k = r * (k*n*2^k) := by
  have stage : (fun i => gross (directEdges a r n (2^i))) =
      (fun i => directCost (2^i) r n) := by
    funext i
    rw [directEdges_price, directCost_eq]
  rw [stage, accumulated_direct, Nat.mul_left_comm, dyadic_total_twice]

#print axioms checkpoint_cut_lower
#print axioms directEdges_feasible
#print axioms directEdges_optimal
#print axioms dyadic_stage_twice
#print axioms dyadic_total_twice

#print axioms dyadic_network_total_lower
#print axioms dyadic_network_total_achieved

end CheckpointedCopying
