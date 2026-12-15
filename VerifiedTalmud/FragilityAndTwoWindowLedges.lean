import VerifiedTalmud.Catalog
/-! 98b:6–10. Under Abaye’s explanation restrict use of a single qualifying ledge to objects expected to break on falling. Assume both ledges meet the height condition. Opposite means directly in front of the window. -/
namespace Talmud.FragilityAndTwoWindowLedges
open Catalog

def paragraph6 : List String := ["מתני׳", "זיז", "שלפני", "חלון", "נותנין", "עליו", "ונוטלין", "ממנו", "בשבת:"]
def paragraph7 : List String := ["גמ׳", "האי", "זיז", "דמפיק", "להיכא", "אילימא", "דמפיק", "לרשות", "הרבים", "ליחוש", "דילמא", "נפיל", "ואתי", "לאיתויי", "אלא", "דמפיק", "לרשות", "היחיד", "פשיטא"]
def paragraph8 : List String := ["אמר", "אביי", "לעולם", "דמפיק", "לרשות", "הרבים", "ומאי", "נותנין", "עליו", "דקתני", "כלים", "הנשברים:"]
def paragraph9 : List String := ["תניא", "נמי", "הכי", "זיז", "שלפני", "החלון", "היוצא", "לרשות", "הרבים", "נותנין", "עליו", "קערות", "וכוסות", "קיתוניות", "וצלוחיות"]
def paragraph10 : List String := ["ומשתמש", "בכל", "הכותל", "עד", "עשרה", "התחתונים", "ואם", "יש", "זיז", "אחד", "למטה", "ממנו", "משתמש", "בו", "ובעליון", "אין", "משתמש", "בו", "אלא", "כנגד", "חלונו"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10
abbrev mayPlace (fragile lower opposite : Bool) := fragile && (!lower || opposite)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 28).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase (f o : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 18).take 5 = ["ליחוש", "דילמא", "נפיל", "ואתי", "לאיתויי"] ∧
     (words.drop 28).take 6 = ["אמר", "אביי", "לעולם", "דמפיק", "לרשות", "הרבים"] ∧
     (words.drop 38).take 2 = ["כלים", "הנשברים:"]) ∧
    (mayPlace f false o = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases o <;> decide

theorem consequence (f o : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 61).take 6 = ["ואם", "יש", "זיז", "אחד", "למטה", "ממנו"] ∧
     (words.drop 69).take 7 = ["ובעליון", "אין", "משתמש", "בו", "אלא", "כנגד", "חלונו"]) ∧
    (mayPlace f false o ≠ mayPlace f true o ↔ f = true ∧ o = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases o <;> decide

end Talmud.FragilityAndTwoWindowLedges
