import VerifiedTalmud.Catalog
/-! 43b:1–3. The first flag marks that he designated the two honeycombs before Shabbat, the second an intention to trap the bees. Without designation they are set aside, and covering is forbidden. The flags are as before. He must leave an opening so the hive is not a trap; with designation and no trapping, covering is permitted. -/
namespace Talmud.CoveringTheBeehiveWithoutTrapping
open Catalog

def paragraph1 : List String := ["דאיכא", "דבש", "בימות", "הגשמים", "דליכא", "דבש", "מאי", "איכא", "למימר", "לא", "נצרכא", "אלא", "לאותן", "שתי", "חלות", "והא", "מוקצות", "נינהו", "דחשיב", "עלייהו", "הא", "לא", "חשיב", "עלייהו", "מאי", "אסור"]
def paragraph2 : List String := ["אי", "הכי", "הא", "דתני", "ובלבד", "שלא", "יתכוין", "לצוד", "לפלוג", "ולתני", "בדידה", "בד\"א", "כשחישב", "עליהן", "אבל", "לא", "חישב", "עליהן", "אסור", "הא", "קמ\"ל", "אע\"פ", "שחישב", "עליהן", "ובלבד", "שלא", "יתכוין", "לצוד"]
def paragraph3 : List String := ["מני", "אי", "ר\"ש", "לית", "לי'", "מוקצה", "אי", "ר'", "יהודה", "כי", "לא", "מתכוין", "מאי", "הוי", "הא", "דבר", "שאין", "מתכוין", "אסור", "לעולם", "ר'", "יהודה", "מאי", "ובלבד", "שלא", "יתכוין", "לצוד", "שלא", "יעשנה", "כמצודה", "דלישבוק", "להו", "רווחא", "כי", "היכי", "דלא", "ליתצדו", "ממילא"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev mayCover (thoughtOfThem intendsTrap : Bool) : Bool := thoughtOfThem && !intendsTrap

theorem textualCase (i : Bool) :
    ((words.drop 20).take 6 = ["הא", "לא", "חשיב", "עלייהו", "מאי", "אסור"]) ∧
    (mayCover false i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence  :
    ((words.drop 81).take 3 = ["שלא", "יעשנה", "כמצודה"]) ∧
    (mayCover true true = false ∧ mayCover true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CoveringTheBeehiveWithoutTrapping
