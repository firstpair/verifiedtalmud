import VerifiedTalmud.Catalog
/-! 23b:3–5. The flag marks an act done for the sake of Heaven, which is the reading the next statement supplies. Ulla himself states only the outcomes. Let t and m rank a transgression for its own sake and a commandment not for its own sake. The objection from Rav’s teaching follows in the text. -/
namespace Talmud.TamarAndZimri
open Catalog

def paragraph3 : List String := ["אמר", "עולא", "תמר", "זינתה", "זמרי", "זינה"]
def paragraph4 : List String := ["תמר", "זינתה", "יצאו", "ממנה", "מלכים", "ונביאים", "זמרי", "זינה", "נפלו", "עליו", "כמה", "רבבות", "מישראל"]
def paragraph5 : List String := ["אמר", "ר\"נ", "בר", "יצחק", "גדולה", "עבירה", "לשמה", "ממצוה", "שלא", "לשמה", "והאמר", "רב", "יהודה", "אמר", "רב", "לעולם", "יעסוק", "אדם", "בתורה", "ובמצות", "אפי'", "שלא", "לשמן", "שמתוך", "שלא", "לשמן", "בא", "לשמן"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev goodOutcome (forHeaven : Bool) := forHeaven

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 1).take 1 = ["עולא"]) else
  if p = «tamar» then decide ((words.drop 2).take 1 = ["תמר"]) else
  if p = «zimri» then decide ((words.drop 4).take 1 = ["זמרי"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 21).take 2 = ["בר", "יצחק"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 31).take 1 = ["יהודה"]) else
  if p = «rav» then decide ((words.drop 31).take 3 = ["יהודה", "אמר", "רב"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «tamar» = true ∧
     inPassage «zimri» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 6).take 13 = ["תמר", "זינתה", "יצאו", "ממנה", "מלכים", "ונביאים", "זמרי", "זינה", "נפלו", "עליו", "כמה", "רבבות", "מישראל"]) ∧
    (goodOutcome a ≠ goodOutcome b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (m t : Nat) :
    (inPassage «ulla» = true ∧
     inPassage «tamar» = true ∧
     inPassage «zimri» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 23).take 6 = ["גדולה", "עבירה", "לשמה", "ממצוה", "שלא", "לשמה"] ∧
     (words.drop 42).take 5 = ["שמתוך", "שלא", "לשמן", "בא", "לשמן"]) ∧
    (m < t → ¬ t ≤ m) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TamarAndZimri
