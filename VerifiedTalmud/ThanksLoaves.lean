import VerifiedTalmud.Catalog

namespace Talmud.ThanksLoaves
open Catalog

/- SOURCE: Menachot 81a:4–7.
MODELING: Location and quantity are different objections. Count forty loaves per obligation. Model the owner’s available share conservatively by reserving four per possible obligation. This last reconstruction follows the English gloss. -/

def outside (via authority : Person) (inside : Prop) :=
  via = «abaye» ∧ authority = «rabbi-yochanan-b-napacha» ∧
  ∀ sacred : Prop, (sacred → inside) ∧ (¬ sacred → ¬ inside)

def supply (who : Person) (actual extra : Nat) :=
  who = «rav-shesha-b-rav-idi» ∧ (actual = 1 ∨ actual = 2) ∧ 40*actual + extra = 80

theorem noUniformPlace (p : Prop) :
    ¬ outside «abaye» «rabbi-yochanan-b-napacha» p := by
  exact fun h => (h.2.2 False).2 id ((h.2.2 True).1 trivial)

theorem alternatives (a e : Nat) :
    supply «rav-shesha-b-rav-idi» a e ↔ (a = 1 ∧ e = 40) ∨ (a = 2 ∧ e = 0) := by
  simp only [supply,true_and]
  omega

theorem cost {a e : Nat} (h : supply «rav-shesha-b-rav-idi» a e) :
    (80 - 4*a) - (80 - 4*2) = e/10 := by
  unfold supply at h
  omega

theorem noFixedReserve (r : Nat) :
    ¬ ∀ a e, supply «rav-shesha-b-rav-idi» a e → r = 4*a := by
  intro h
  have a := h 1 40 ((alternatives _ _).mpr (Or.inl ⟨rfl,rfl⟩))
  have b := h 2 0 ((alternatives _ _).mpr (Or.inr ⟨rfl,rfl⟩))
  omega

end Talmud.ThanksLoaves
