import VerifiedTalmud.Catalog
/-! 102a:1–3. The flags mark that the act began unwittingly and that it ended unwittingly. One is liable only when both beginning and end are unwitting. Rava sets the case in one who carries the object four cubits. The flags mark that he remembered before the object came to rest and that it came to rest. He is liable only if it rested while he was still unaware. -/
namespace Talmud.BeginningAndEndUnwitting
open Catalog

def paragraph1 : List String := ["מתני׳", "הזורק", "ונזכר", "מאחר", "שיצתה", "מידו", "קלטה", "אחר", "קלטה", "כלב", "או", "שנשרפה", "פטור", "זרק", "לעשות", "חבורה", "בין", "באדם", "ובין", "בבהמה", "ונזכר", "עד", "שלא", "נעשית", "חבורה", "פטור", "זה", "הכלל", "כל", "חייבי", "חטאות", "אינן", "חייבין", "עד", "שתהא", "תחלתן", "וסופן", "שגגה", "תחלתן", "שגגה", "וסופן", "זדון", "תחילתן", "זדון", "וסופן", "שגגה", "פטורין", "עד", "שתהא", "תחילתן", "וסופן", "שגגה:"]
def paragraph2 : List String := ["גמ׳", "הא", "נחה", "חייב", "והלא", "נזכר", "ותנן", "כל", "חייבי", "חטאות", "אינן", "חייבין", "עד", "שתהא", "תחלתן", "וסופן", "שגגה", "אמר", "רב", "כהנא", "סיפא", "אתאן", "ללכתא", "ומתנא"]
def paragraph3 : List String := ["לכתא", "ומתנא", "אוגדו", "בידו", "הוא", "כגון", "שנתכוין", "לעשות", "חבורה", "הא", "נמי", "תנינא", "הזורק", "לעשות", "חבורה", "בין", "באדם", "בין", "בבהמה", "ונזכר", "עד", "שלא", "נעשית", "חבורה", "פטור", "אלא", "אמר", "רבא", "במעביר"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev sinOfferingDue (startUnwitting endUnwitting : Bool) : Bool := startUnwitting && endUnwitting
abbrev carrierLiable (remembered rested : Bool) : Bool := rested && !remembered

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 102).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (b e : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 33).take 5 = ["עד", "שתהא", "תחלתן", "וסופן", "שגגה"]) ∧
    (sinOfferingDue b e = true ↔ b = true ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases e <;> decide

theorem consequence (r t : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 101).take 4 = ["אלא", "אמר", "רבא", "במעביר"]) ∧
    (carrierLiable r t = true ↔ r = false ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases t <;> decide

end Talmud.BeginningAndEndUnwitting
