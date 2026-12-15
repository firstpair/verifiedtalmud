import VerifiedTalmud.Catalog
/-! 143b:3. A field, a matter (inyan) and a half: one each, three matters. Rav Yosef against Rabba; anyone the model marks as followed is Rav Yosef. -/
namespace Talmud.ThreeRulingsForRavYosef
open Catalog

def words : List String := ["והלכתא", "כוותיה", "דרב", "יוסף", "בשדה", "ענין", "ומחצה"]

abbrev matters (field inyan half : Nat) : Nat := field + inyan + half
abbrev followed (p : Person) : Bool := decide (p = «rav-yosef-b-chiyya»)

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 2).take 2 = ["דרב", "יוסף"]) else
  false

theorem textualCase  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 4).take 3 = ["בשדה", "ענין", "ומחצה"]) ∧
    (matters 1 1 1 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 0).take 4 = ["והלכתא", "כוותיה", "דרב", "יוסף"]) ∧
    (∀ p : Person, followed p = true → p = «rav-yosef-b-chiyya») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

end Talmud.ThreeRulingsForRavYosef
