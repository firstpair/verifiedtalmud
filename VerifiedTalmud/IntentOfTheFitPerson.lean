import VerifiedTalmud.Catalog
/-! 5b:5–6. The flags mark a person, an item and a place fit for the service. Rava requires all three. Same flags. The omer is a novelty and not a fit item for this rule, so intent not for its sake does not disqualify it. -/
namespace Talmud.IntentOfTheFitPerson
open Catalog

def paragraph5 : List String := ["ורבא", "אמר", "מנחת", "העומר", "שקמצה", "שלא", "לשמה", "כשירה", "ושיריה", "נאכלין", "ואינה", "צריכה", "מנחת", "העומר", "אחרת", "להתירה", "שאין", "מחשבה", "מועלת", "אלא", "במי", "שראוי", "לעבודה", "ובדבר", "הראוי", "לעבודה", "ובמקום", "הראוי", "לעבודה"]
def paragraph6 : List String := ["במי", "שראוי", "לעבודה", "לאפוקי", "כהן", "בעל", "מום", "ובדבר", "הראוי", "לעבודה", "לאפוקי", "מנחת", "העומר", "דלא", "חזיא", "דחדוש", "הוא", "ובמקום", "הראוי", "לעבודה", "לאפוקי", "נפגם", "המזבח:"]

def words : List String := paragraph5 ++ paragraph6
abbrev intentEffective (fitPerson fitItem fitPlace : Bool) : Bool := fitPerson && fitItem && fitPlace

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["ורבא", "אמר", "מנחת"]) else
  false

theorem textualCase (i l : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 20).take 9 = ["במי", "שראוי", "לעבודה", "ובדבר", "הראוי", "לעבודה", "ובמקום", "הראוי", "לעבודה"]) ∧
    (intentEffective true true true = true ∧ intentEffective false i l = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases l <;> decide

theorem consequence (p l : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 39).take 7 = ["לאפוקי", "מנחת", "העומר", "דלא", "חזיא", "דחדוש", "הוא"]) ∧
    (intentEffective p false l = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases l <;> decide

end Talmud.IntentOfTheFitPerson
