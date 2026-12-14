import VerifiedTalmud.Catalog
/-! 54b:4–6. The camp is c parasangs and the mountain m, which he matched to the camp. Add his height, the axe and the leap, each ten cubits. -/
namespace Talmud.OgAndTheThreeTens
open Catalog

def paragraph4 : List String := ["אבן", "שבקש", "עוג", "מלך", "הבשן", "לזרוק", "על", "ישראל", "גמרא", "גמירי", "לה", "אמר", "מחנה", "ישראל", "כמה", "הוי", "תלתא", "פרסי", "איזיל", "ואיעקר", "טורא", "בר", "תלתא", "פרסי", "ואישדי", "עלייהו", "ואיקטלינהו", "אזל", "עקר", "טורא", "בר", "תלתא", "פרסי", "ואייתי", "על", "רישיה", "ואייתי", "קודשא", "בריך", "הוא", "עליה", "קמצי", "ונקבוה", "ונחית", "בצואריה"]
def paragraph5 : List String := ["הוה", "בעי", "למשלפה", "משכי", "שיניה", "להאי", "גיסא", "ולהאי", "גיסא", "ולא", "מצי", "למשלפה", "והיינו", "דכתיב", "(תהלים", "ג,", "ח)", "שני", "רשעים", "שברת", "וכדר'", "שמעון", "בן", "לקיש", "דא\"ר", "שמעון", "בן", "לקיש", "מאי", "דכתיב", "שני", "רשעים", "שברת", "אל", "תקרי", "שברת", "אלא", "שרבבת"]
def paragraph6 : List String := ["משה", "כמה", "הוה", "עשר", "אמות", "שקיל", "נרגא", "בר", "עשר", "אמין", "שוור", "עשר", "אמין", "ומחייה", "בקרסוליה", "וקטליה."]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6


def inPassage (p : Person) : Bool :=
  if p = «og» then decide ((words.drop 2).take 1 = ["עוג"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 66).take 3 = ["שמעון", "בן", "לקיש"]) else
  if p = «moses» then decide ((words.drop 83).take 1 = ["משה"]) else
  false

theorem textualCase (c m : Nat) :
    (inPassage «og» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «moses» = true ∧
     (words.drop 12).take 6 = ["מחנה", "ישראל", "כמה", "הוי", "תלתא", "פרסי"]) ∧
    (c = 3 → m = c → m = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (h a j : Nat) :
    (inPassage «og» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «moses» = true ∧
     (words.drop 88).take 8 = ["שקיל", "נרגא", "בר", "עשר", "אמין", "שוור", "עשר", "אמין"]) ∧
    (h = 10 → a = 10 → j = 10 → h + a + j = 30) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.OgAndTheThreeTens
