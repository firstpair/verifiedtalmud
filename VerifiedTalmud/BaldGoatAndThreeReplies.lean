import VerifiedTalmud.Catalog
/-! 152a:5–6. Take four and eight as prices in one coin, as the heretic and Rabbi Yehoshua ben Korḥa state them. Count three remarks and three answers, as the closing line says. -/
namespace Talmud.BaldGoatAndThreeReplies
open Catalog

def paragraph5 : List String := ["א\"ל", "ההוא", "גוזאה", "לר'", "יהושע", "בן", "קרחה", "מהכא", "לקרחינא", "כמה", "הוי", "א\"ל", "כמהכא", "לגוזניא", "א\"ל", "צדוקי", "ברחא", "קרחא", "בארבעה", "אמר", "ליה", "עיקרא", "שליפא", "בתמניא"]
def paragraph6 : List String := ["חזייה", "דלא", "סיים", "מסאניה", "א\"ל", "דעל", "סוס", "מלך", "דעל", "חמור", "בן", "חורין", "ודמנעלי", "בריגלוהי", "בר", "איניש", "דלא", "הא", "ולא", "הא", "דחפיר", "וקביר", "טב", "מיניה", "א\"ל", "גוזא", "גוזא", "תלת", "אמרת", "לי", "תלת", "שמעת", "הדרת", "פנים", "זקן", "שמחת", "לב", "אשה", "(תהלים", "קכז,", "ג)", "נחלת", "ה'", "בנים", "ברוך", "המקום", "שמנעך", "מכולם", "א\"ל", "קרחא", "מצויינא", "אמר", "ליה", "עיקרא", "שליפא", "תוכחה"]

def words : List String := paragraph5 ++ paragraph6


def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-korha» then decide ((words.drop 4).take 3 = ["יהושע", "בן", "קרחה"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rabbi-yehoshua-b-korha» = true ∧
     (words.drop 16).take 3 = ["ברחא", "קרחא", "בארבעה"] ∧
     (words.drop 21).take 3 = ["עיקרא", "שליפא", "בתמניא"]) ∧
    (a = 4 → b = 8 → b = 2*a ∧ b - a = a) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (s h : Nat) :
    (inPassage «rabbi-yehoshua-b-korha» = true ∧
     (words.drop 51).take 5 = ["תלת", "אמרת", "לי", "תלת", "שמעת"]) ∧
    (s = 3 → h = 3 → s = h ∧ s + h = 6) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.BaldGoatAndThreeReplies
