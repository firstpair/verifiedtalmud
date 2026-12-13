import VerifiedTalmud.Catalog

/-!
Jerusalem Sukkah 5:8:6 and Bavli 56b:5–8.
MODELING: read “until his fellow has taken” in its strong sense,
no second turn before *all* colleagues have a turn. Time indexes
awards, not calendar years. We do not reconstruct Jubilee dates.
-/
namespace Talmud.FieldRotation
open Catalog

def distinctWindow {n : Nat} (f : Nat → Fin n) (width : Nat) :=
  ∀ i j, i < j → j < i + width → f i ≠ f j

private theorem capacity {n : Nat} (f : Nat → Fin n) (start : Nat) :
    ∃ i j, i < j ∧ j ≤ n ∧ f (start+i) = f (start+j) := by
  apply Classical.byContradiction
  intro bad
  let slots := (List.range (n+1)).map (fun i => f (start+i))
  have unique : slots.Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ List.pairwise_lt_range
    intro i j _ hj lt eq
    exact bad ⟨i,j,lt,Nat.le_of_lt_succ (List.mem_range.mp hj),eq⟩
  have bound := unique.length_le_of_subset (l₂ := List.finRange n)
    (fun {w} _ => List.mem_finRange w)
  simp [slots] at bound
  omega

theorem period_forced {n : Nat} (f : Nat → Fin n) (h : distinctWindow f n)
    (start : Nat) : f (start+n) = f start := by
  obtain ⟨i,j,lt,hi,eq⟩ := capacity f start
  have k : ¬ start+j < start+i+n := fun z => h _ _ (by omega) z eq
  have : i = 0 := by omega
  have : j = n := by omega
  subst i j
  exact eq.symm

/-- The arrangement is attributed to David and Samuel. The calculation
is reported by Rabbi Abbahu. The predicate keeps the roles distinct. -/
def claim (king seer reporter : Person) (f : Nat → Fin 24) :=
  king = «king-david» ∧ seer = «samuel-(prophet)» ∧ reporter = «rabbi-abahu» ∧
  distinctWindow f 24

theorem first_return (f : Nat → Fin 24)
    (h : claim «king-david» «samuel-(prophet)» «rabbi-abahu» f) (i d : Nat)
    (pos : 0 < d) (short : d ≤ 24) : f (i+d) = f i ↔ d = 24 := by
  constructor
  · intro e
    have k : ¬ d < 24 := fun z => h.2.2.2 i (i+d) (by omega) (by omega) e.symm
    omega
  · rintro rfl
    exact period_forced f h.2.2.2 i

theorem repeats (f : Nat → Fin 24)
    (h : claim «king-david» «samuel-(prophet)» «rabbi-abahu» f) (i cycles : Nat) :
    f (i + cycles * 24) = f i := by
  induction cycles with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, period_forced f h.2.2.2, ih]

theorem exact_return (f : Nat → Fin 24)
    (h : claim «king-david» «samuel-(prophet)» «rabbi-abahu» f) (i d : Nat) :
    f (i + d) = f i ↔ d % 24 = 0 := by
  have r := repeats f h (i+d%24) (d/24)
  rw [show i+d%24+d/24*24 = i+d by omega] at r
  rw [r]
  by_cases z : d%24 = 0
  · simp [z]
  · rw [first_return f h i (d%24) (by omega) (by omega)]
    omega

theorem one_schedule :
    claim «king-david» «samuel-(prophet)» «rabbi-abahu» (fun i => ⟨i%24,by omega⟩) := by
  refine ⟨rfl,rfl,rfl,?_⟩
  intro i j a b eq
  have : i%24 = j%24 := congrArg Fin.val eq
  omega

theorem removing_one (f : Nat → Fin 24)
    (h : claim «king-david» «samuel-(prophet)» «rabbi-abahu» f) (g : Nat → Fin 23)
    (start : Nat) :
    ∃ i j, i < j ∧ j ≤ 23 ∧ g (start+i) = g (start+j) ∧ f (start+i) ≠ f (start+j) := by
  obtain ⟨i,j,lt,k,e⟩ := capacity g start
  exact ⟨i,j,lt,k,e,h.2.2.2 _ _ (by omega) (by omega)⟩

/-- Changing the width as well permits a different, shorter rotation.
This distinguishes preservation of an order from fairness in isolation. -/
theorem shorter_period :
    ∃ g : Nat → Fin 23, distinctWindow g 23 ∧ ¬ distinctWindow g 24 := by
  refine ⟨fun i => ⟨i%23,by omega⟩, ?_, ?_⟩
  · intro i j a b e
    have : i%23 = j%23 := congrArg Fin.val e
    omega
  · exact fun h => h 0 23 (by decide) (by decide) rfl

theorem adjacent_is_weaker :
    ∃ f : Nat → Fin 24, distinctWindow f 2 ∧
      ¬ claim «king-david» «samuel-(prophet)» «rabbi-abahu» f := by
  refine ⟨fun i => ⟨i%2,by omega⟩, ?_, ?_⟩
  · intro i j a b e
    have : i%2 = j%2 := congrArg Fin.val e
    omega
  · exact fun h => h.2.2.2 0 2 (by decide) (by decide) rfl

/- Two explanations for Bilgah's position. The first requires both
steps in Abaye's answer. The second is a failure of the watch itself.
The model tests the argument, not anyone's historical responsibility. -/
def reachesWatch (speaker subject : Person) (speech family group absent : Prop) :=
  absent ∨ (speaker = abaye ∧ subject = «miriam-the-daughter-of-bilgah» ∧ speech ∧ family ∧ group)

theorem missing_bridge (family group absent : Prop) :
    (reachesWatch abaye «miriam-the-daughter-of-bilgah» True family group absent ∧
      ¬ reachesWatch abaye «miriam-the-daughter-of-bilgah» False family group absent) ↔
      family ∧ group ∧ ¬absent := by
  simp [reachesWatch]
  grind

theorem penalty_underdetermines :
    ∀ f g : Prop, ∃ s a : Prop,
      reachesWatch abaye «miriam-the-daughter-of-bilgah» s f g a ∧ ¬s := by
  intro f g
  exact ⟨False,True,.inl trivial,id⟩

end Talmud.FieldRotation
