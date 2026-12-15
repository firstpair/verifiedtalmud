import VerifiedTalmud.Catalog
/-! 52a:1. The first flag marks rejoicing (otherwise mourning), the second that the evil inclination rules. At the future eulogy for the house of David people mourn and the inclination does not rule, yet men and women stand apart; the model gives that case no risk. Now people rejoice and the inclination rules, so the risk is greater than at the eulogy where separation was already required, and the conclusion follows a fortiori. David is named for the family of his house in the verse. -/
namespace Talmud.MenAndWomenApartAFortiori
open Catalog

def words : List String := ["(זכריה", "יב,", "יב)", "וספדה", "הארץ", "משפחות", "משפחות", "לבד", "משפחת", "בית", "דוד", "לבד", "ונשיהם", "לבד", "אמרו", "והלא", "דברים", "ק\"ו", "ומה", "לעתיד", "לבא", "שעוסקין", "בהספד", "ואין", "יצר", "הרע", "שולט", "בהם", "אמרה", "תורה", "אנשים", "לבד", "ונשים", "לבד", "עכשיו", "שעסוקין", "בשמחה", "ויצה\"ר", "שולט", "בהם", "על", "אחת", "כמה", "וכמה"]

abbrev levityRisk (rejoicing inclinationRules : Bool) : Nat := (if rejoicing then 1 else 0) + (if inclinationRules then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «king-david» then decide ((words.drop 10).take 1 = ["דוד"]) else
  false

theorem textualCase (r i : Bool) :
    (inPassage «king-david» = true ∧
     (words.drop 30).take 4 = ["אנשים", "לבד", "ונשים", "לבד"]) ∧
    (levityRisk false false = 0 ∧ levityRisk r i ≥ levityRisk false false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases i <;> decide

theorem consequence  :
    (inPassage «king-david» = true ∧
     (words.drop 40).take 4 = ["על", "אחת", "כמה", "וכמה"]) ∧
    (levityRisk true true = 2 ∧ levityRisk true true > levityRisk false false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MenAndWomenApartAFortiori
