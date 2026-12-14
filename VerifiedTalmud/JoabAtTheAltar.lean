import VerifiedTalmud.Catalog
/-! 48b:12–13. The first flag marks execution by the king; the second the view that the property of those he executes is his. This is why Joab’s flight to the altar is understood on that view. A true flag means Joab is killed. He says that then the curses pass from him; if he is spared they remain on him. -/
namespace Talmud.JoabAtTheAltar
open Catalog

def paragraph12 : List String := ["בשלמא", "למאן", "דאמר", "נכסיהן", "למלך", "היינו", "דכתיב", "(מלכים", "א", "ב,", "כח)", "וינס", "יואב", "אל", "אהל", "ה'", "ויחזק", "בקרנות", "המזבח", "וכתיב", "(מלכים", "א", "ב,", "כב)", "ויאמר", "לא", "(אצא)", "כי", "פה", "אמות", "אלא", "למאן", "דאמר", "נכסיהן", "ליורשין", "מאי", "נפקא", "ליה", "מינה", "לחיי", "שעה"]
def paragraph13 : List String := ["(מלכים", "א", "ב,", "ל)", "וישב", "בניהו", "את", "המלך", "דבר", "לאמר", "כה", "דיבר", "יואב", "וכה", "ענני", "אמר", "ליה", "זיל", "אימא", "ליה", "תרתי", "לא", "תעביד", "בהאי", "גברא", "אי", "קטלית", "ליה", "קבול", "לטותיה", "דלטייה", "אבוך", "ואי", "לא", "שבקיה", "דליקו", "בלטותיה", "דלטייה", "אבוך", "(מלכים", "א", "ב,", "לא)", "ויאמר", "לו", "המלך", "עשה", "כאשר", "דבר", "ופגע", "בו", "וקברתו"]

def words : List String := paragraph12 ++ paragraph13
abbrev heirsInherit (killedByKing propertyToKing : Bool) := !(killedByKing && propertyToKing)
abbrev curseStaysOnJoab (killed : Bool) := !killed

def inPassage (p : Person) : Bool :=
  if p = «yoav» then decide ((words.drop 11).take 2 = ["וינס", "יואב"]) else
  if p = «beniyahu» then decide ((words.drop 45).take 2 = ["וישב", "בניהו"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «yoav» = true ∧
     inPassage «beniyahu» = true ∧
     (words.drop 0).take 5 = ["בשלמא", "למאן", "דאמר", "נכסיהן", "למלך"]) ∧
    (heirsInherit k true = true ↔ k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (k : Bool) :
    (inPassage «yoav» = true ∧
     inPassage «beniyahu» = true ∧
     (words.drop 61).take 5 = ["תרתי", "לא", "תעביד", "בהאי", "גברא"]) ∧
    (curseStaysOnJoab k = false ↔ k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.JoabAtTheAltar
