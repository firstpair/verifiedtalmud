import VerifiedTalmud.Catalog
/-! 94b:13–14. The numbers only order the effort: more had they known. The flags mark deception by others and a mistake of his own making, as in the answer about Mar Zutra’s assumption. -/
namespace Talmud.GreetingMistakenForHonor
open Catalog

def paragraph13 : List String := ["כי", "הא", "דמר", "זוטרא", "בריה", "דרב", "נחמן", "הוה", "קאזיל", "מסיכרא", "לבי", "מחוזא", "ורבא", "ורב", "ספרא", "הוו", "קא", "אתו", "לסיכרא", "פגעו", "אהדדי", "הוא", "סבר", "לאפיה", "הוא", "דקאתו", "אמר", "להו", "למה", "להו", "לרבנן", "דטרוח", "ואתו", "כולי", "האי", "א\"ל", "רב", "ספרא", "אנן", "לא", "הוה", "ידעינן", "דקאתי", "מר", "אי", "הוה", "ידעינן", "טפי", "הוה", "טרחינן"]
def paragraph14 : List String := ["א\"ל", "רבא", "מ\"ט", "אמרת", "ליה", "הכי", "דאחלישתיה", "לדעתיה", "א\"ל", "והא", "קא", "מטעינן", "ליה", "איהו", "הוא", "דקא", "מטעי", "נפשיה"]

def words : List String := paragraph13 ++ paragraph14
abbrev effort (known : Bool) : Nat := if known then 2 else 1
abbrev wrongful (othersMislead selfMistaken : Bool) := othersMislead && !selfMistaken

def inPassage (p : Person) : Bool :=
  if p = «mar-zutra-b-rav-nachman» then decide ((words.drop 2).take 5 = ["דמר", "זוטרא", "בריה", "דרב", "נחמן"]) else
  if p = «rava» then decide ((words.drop 12).take 3 = ["ורבא", "ורב", "ספרא"]) else
  if p = «rav-safra» then decide ((words.drop 36).take 3 = ["רב", "ספרא", "אנן"]) else
  false

theorem textualCase  :
    (inPassage «mar-zutra-b-rav-nachman» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-safra» = true ∧
     (words.drop 44).take 6 = ["אי", "הוה", "ידעינן", "טפי", "הוה", "טרחינן"]) ∧
    (effort false < effort true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (o : Bool) :
    (inPassage «mar-zutra-b-rav-nachman» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-safra» = true ∧
     (words.drop 63).take 5 = ["איהו", "הוא", "דקא", "מטעי", "נפשיה"]) ∧
    (wrongful o true = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.GreetingMistakenForHonor
