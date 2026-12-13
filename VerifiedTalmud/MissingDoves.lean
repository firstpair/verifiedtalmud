import VerifiedTalmud.Catalog

/-!
SOURCE: Beitzah 10b:2–15 and 11a:1–7.
MODEL: Separate what a change in the count forces from presumptions about
identity. The pouch readings remain unattributed individually. For hopping
birds the stated distance and visibility screens restrict possible sources.
-/

namespace Talmud.MissingDoves
open Catalog

def stock (before found left arrived : Nat) : Prop :=
  left ≤ before ∧ before - left + arrived = found

theorem surplus (before found left arrived : Nat) (h : stock before found left arrived)
    (more : found > before) : arrived ≥ found-before ∧ arrived > 0 := by
  unfold stock at h
  omega

theorem deficitAmbiguous (before found : Nat) (h : found < before) (hf : 0 < found) :
    stock before found (before-found) 0 ∧ stock before found before found ∧
    before - found ≠ before := by
  unfold stock
  omega

/-- The retention reading of the two numerical examples, in dinars. -/
def retained (sage : Person) (stored found removed added : Nat) : Prop :=
  sage = «rabi» ∧ stock stored found removed added ∧ (removed = 0 ∨ added = 0)

theorem minimalChange (a b x y : Nat) (h : retained «rabi» a b x y) :
    x = a - b ∧ y = b - a ∧ a - x = min a b := by
  unfold retained stock at h
  omega

theorem costOfReplacement (a b x y : Nat) (h : retained «rabi» a b x y) :
    a+b = x+y + 2*min a b := by
  have := minimalChange _ _ _ _ h
  omega

/-- Compare the two versions of where the pouch dispute applies.
    The report does not identify which sage gave which version. -/
abbrev versions (first second : Person) (disputeOnTwo : Bool) (twoPouches : Bool)
    (nasiKeeps sagesKeep : Bool) : Prop :=
  ((first = «rabbi-yochanan-b-napacha» ∧ second = «rabbi-elazar-b-pedat») ∨
   (second = «rabbi-yochanan-b-napacha» ∧ first = «rabbi-elazar-b-pedat»)) ∧
    ((disputeOnTwo = twoPouches ∧ nasiKeeps = true ∧ sagesKeep = false) ∨
     (disputeOnTwo ≠ twoPouches ∧ nasiKeeps = twoPouches ∧ sagesKeep = twoPouches))

theorem noReverse (d p n s : Bool)
    (h : versions «rabbi-yochanan-b-napacha» «rabbi-elazar-b-pedat» d p n s) :
    (s = true → n = true) ∧ (n ≠ s ↔ d = p) := by
  rcases h.2 with ⟨e,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ <;> simp [e]

theorem needMobility (d n s : Bool)
    (h : versions «rabbi-yochanan-b-napacha» «rabbi-elazar-b-pedat» d true n s) :
    n = true ∧ (s = false ↔ d = true) := by
  rcases h.2 with ⟨e,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ <;> simp [e]

abbrev separable (sage : Person) (bird tied : Bool) : Prop :=
  (sage = «rav-ashi» ∧ (bird = true ∨ tied = false)) ∨ sage = «rabi»

theorem wornKnot (bird tied : Bool) :
    (separable «rabi» bird tied ∧ ¬ separable «rav-ashi» bird tied) ↔
    bird = false ∧ tied = true := by
  cases bird <;> cases tied <;> decide

/-- A possible rival source survives both exclusion tests. -/
def candidate (speaker : Person) (distance : Nat) (visible : Bool) : Prop :=
  speaker = «mar-ukva-b-chama» ∧ distance ≤ 50 ∧ visible = true

theorem corner (d : Nat) (v : Bool) :
    (d ≤ 50 ∧ ¬ candidate «mar-ukva-b-chama» d v) ↔ d ≤ 50 ∧ v = false := by
  cases v <;> simp [candidate]

theorem lastCubit (d : Nat) :
    (candidate «mar-ukva-b-chama» d true ∧
     ¬ candidate «mar-ukva-b-chama» (d+1) true) ↔ d = 50 := by
  simp [candidate]
  omega

theorem closerExcluded (near far : Nat) (h : near < far) (k : far ≤ 50) :
    ¬ candidate «mar-ukva-b-chama» near false ∧
    candidate «mar-ukva-b-chama» far true ∧ near < 50 := by
  simp [candidate, k]
  omega

end Talmud.MissingDoves
