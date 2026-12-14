import VerifiedTalmud.Catalog
/-! 83b:5. The flags record ritual impurity and performing the service. The verse addressed to Aaron and his sons is cited only for the impure. -/
namespace Talmud.ImpureServiceDeath
open Catalog

def words : List String := ["וטמא", "ששימש", "כדבעא", "מיניה", "רב", "חייא", "בר", "אבין", "מרב", "יוסף", "מניין", "לטמא", "ששימש", "שהוא", "במיתה", "דכתיב", "(ויקרא", "כב,", "ב)", "דבר", "אל", "אהרן", "ואל", "בניו", "וינזרו", "מקדשי", "בני", "ישראל", "ולא", "יחללו", "את", "שם", "קדשי"]

abbrev death (impure served : Bool) := impure && served

def inPassage (p : Person) : Bool :=
  if p = «rav-hiyya-b-avin» then decide ((words.drop 5).take 3 = ["חייא", "בר", "אבין"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 8).take 2 = ["מרב", "יוסף"]) else
  if p = «aaron» then decide ((words.drop 21).take 1 = ["אהרן"]) else
  false

theorem textualCase (i s : Bool) :
    (inPassage «rav-hiyya-b-avin» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «aaron» = true ∧
     (words.drop 10).take 5 = ["מניין", "לטמא", "ששימש", "שהוא", "במיתה"]) ∧
    (death i s = true ↔ i = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-hiyya-b-avin» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «aaron» = true ∧
     (words.drop 28).take 4 = ["ולא", "יחללו", "את", "שם"]) ∧
    (death false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ImpureServiceDeath
