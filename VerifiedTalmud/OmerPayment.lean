import VerifiedTalmud.Catalog

namespace Talmud.OmerPayment
open Catalog
set_option autoImplicit false

/-! Compare explanations of the tithe on the remainder.
The objection from the amount paid is reported by Rav Kahana bar
Tahlifa and accepted by Rabbi Yohanan as the explanation of Akiva.
Use commensurable accounting units, not grain-to-flour conversion. -/
def remainder (total needed : Nat) := total - needed

def taxable (paid total needed : Nat) := total - max paid needed

def supports (p : Person) (paid total needed : Nat) :=
  (p = «rav-kahana-b-tahalifa» ∨ p = «rabbi-yochanan-b-napacha») ∧
    paid = needed ∧ needed ≤ total

/-! Rav Sheshet points to the contrast with a fully purchased lot.
The other objection supplies a payment premise explaining this contrast. -/
def challenge (speaker : Person) (paid total needed : Nat) :=
  (speaker = «rav-sheshet» ∧ 0 < taxable paid total needed ∧ taxable total total needed = 0) ∨
  (speaker = «rav-kahana-b-tahalifa» ∧ supports speaker paid total needed)

theorem full_contrast (paid total needed : Nat) (h : needed < total)
    (k : challenge «rav-kahana-b-tahalifa» paid total needed) :
    challenge «rav-sheshet» paid total needed := by
  simp [challenge,supports,show «rav-kahana-b-tahalifa» ≠ «rav-sheshet» by decide] at k
  exact Or.inl ⟨rfl,by unfold taxable; omega⟩

theorem contrast_weaker (needed extra : Nat) :
    ∃ total paid, total = needed + extra + 2 ∧ needed < paid ∧
      challenge «rav-sheshet» paid total needed ∧
      ¬challenge «rav-kahana-b-tahalifa» paid total needed := by
  refine ⟨needed+extra+2,needed+1,rfl,by omega,Or.inl ⟨rfl,?_⟩,?_⟩
  · unfold taxable
    omega
  · simp [challenge,supports,show «rav-kahana-b-tahalifa» ≠ «rav-sheshet» by decide]

theorem entire_remainder (paid total needed : Nat) (k : needed < total)
    (h : needed ≤ paid) :
    taxable paid total needed = remainder total needed ↔
    supports «rav-kahana-b-tahalifa» paid total needed := by
  simp [taxable,remainder,supports]
  omega

theorem exact_shortfall (paid total needed : Nat) (h : needed ≤ paid) (k : paid ≤ total) :
    remainder total needed - taxable paid total needed = paid - needed := by
  unfold taxable remainder
  omega

theorem no_blanket_inference (paid total needed : Nat)
    (h : supports «rabbi-yochanan-b-napacha» paid total needed) (k : needed < total) :
    0 < taxable paid total needed ∧ taxable total total needed = 0 := by
  unfold supports at h
  unfold taxable
  omega

theorem indistinguishable (paid total needed : Nat)
    (h : supports «rav-kahana-b-tahalifa» paid total needed) :
    taxable paid total needed = taxable total total needed ↔ needed = total := by
  unfold supports at h
  unfold taxable
  omega

theorem coverage_required (paid total needed : Nat) (k : paid < needed) (l : needed < total) :
    taxable paid total needed = remainder total needed ∧
      ¬ supports «rav-kahana-b-tahalifa» paid total needed := by
  simp [taxable,remainder,supports]
  omega

end Talmud.OmerPayment
