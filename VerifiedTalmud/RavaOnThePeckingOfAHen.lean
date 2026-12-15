import VerifiedTalmud.Catalog
/-! 4a:7. The aligned explanation contrasts collection by small installments with collection all at once. The illustration uses one unit per peck and a debt of three. With one unit as the illustrative peck size, only a total greater than one leaves a balance. The passage specifies no numerical size. -/
namespace Talmud.RavaOnThePeckingOfAHen
open Catalog

def words : List String := ["והיינו", "דאמר", "רבא", "מאי", "דכתיב", "(איוב", "ל,", "כד)", "אך", "לא", "בעי", "ישלח", "יד", "אם", "בפידו", "להן", "שוע", "אמר", "להן", "הקב\"ה", "לישראל", "כשאני", "דן", "את", "ישראל", "אין", "אני", "דן", "אותם", "כעובדי", "כוכבים", "דכתיב", "(יחזקאל", "כא,", "לב)", "עוה", "עוה", "עוה", "אשימנה", "וגו'", "אלא", "אני", "נפרע", "מהן", "כפיד", "של", "תרנגולת"]

abbrev firstCollection (gradual : Bool) (debt : Nat) := if gradual then min 1 debt else debt

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 25).take 6 = ["אין", "אני", "דן", "אותם", "כעובדי", "כוכבים"]) ∧
    (firstCollection true 3 = 1 ∧ firstCollection false 3 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 40).take 7 = ["אלא", "אני", "נפרע", "מהן", "כפיד", "של", "תרנגולת"]) ∧
    (firstCollection true d < d ↔ 1 < d) := by
  refine ⟨by decide, ?_⟩
  simp only [firstCollection, if_true]; omega

end Talmud.RavaOnThePeckingOfAHen
