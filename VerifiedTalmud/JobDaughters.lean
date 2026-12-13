import VerifiedTalmud.Catalog
/-! Bava Batra 16b:6–8. Read the three names and ordinal positions
in the reply to Resh Lakish. Rabbi Yoḥanan locates doubling in beauty,
not number. Model only the numerical part of the exchange. -/
namespace Talmud.JobDaughters
open Catalog

def names : List String := ["ויקרא", "שם", "האחת", "ימימה", "ושם", "השנית", "קציעה", "ושם", "השלישית", "קרן", "הפוך"]

def daughters := [«jemima»,«keziah»,«keren-happuch»]
def family (p : Person) (i : Nat) (d : Person) := p = «job-of-uz» ∧ daughters[i]? = some d
theorem count : daughters.Nodup ∧ daughters.length = 3 ∧ daughters.length ≠ 2*3 := by decide
theorem middle (p : Person) : family «job-of-uz» 1 p ↔ p = «keziah» := by
  simp [family,daughters,eq_comm]
theorem ends : family «job-of-uz» 0 «jemima» ∧ family «job-of-uz» 2 «keren-happuch» ∧ «jemima» ≠ «keren-happuch» := by
  unfold family
  decide
theorem noFourth (n : Nat) (p : Person) (h : family «job-of-uz» n p) : n < 3 := by
  have a := List.getElem?_eq_some_iff.mp h.2
  obtain ⟨b,_⟩ := a
  simpa [daughters] using b

end Talmud.JobDaughters
