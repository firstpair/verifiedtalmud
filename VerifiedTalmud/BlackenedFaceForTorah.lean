import VerifiedTalmud.Catalog
/-! 100a:13–14. The flag records the stated hardship in this world. The model records only the stated direction. Rabbi Tanḥum’s saying pairs hunger with satisfaction in the same way. -/
namespace Talmud.BlackenedFaceForTorah
open Catalog

def paragraph13 : List String := ["דרש", "ר'", "יהודה", "ברבי", "סימון", "כל", "המשחיר", "פניו", "על", "דברי", "תורה", "בעולם", "הזה", "הקב\"ה", "מבהיק", "זיויו", "לעולם", "הבא", "שנאמר", "(שיר", "השירים", "ה,", "טו)", "מראהו", "כלבנון", "בחור", "כארזים"]
def paragraph14 : List String := ["אמר", "ר'", "תנחום", "בר'", "חנילאי", "כל", "המרעיב", "עצמו", "על", "דברי", "תורה", "בעולם", "הזה", "הקב\"ה", "משביעו", "לעולם", "הבא", "שנאמר", "(תהלים", "לו,", "ט)", "ירויון", "מדשן", "ביתך", "ונחל", "עדניך", "תשקם"]

def words : List String := paragraph13 ++ paragraph14
abbrev reward (effort : Bool) := effort

def inPassage (p : Person) : Bool :=
  if p = «rebbi-yehudah-b-rebbi-simon» then decide ((words.drop 2).take 3 = ["יהודה", "ברבי", "סימון"]) else
  if p = «rabbi-tanchum-b-chanilai» then decide ((words.drop 29).take 1 = ["תנחום"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rebbi-yehudah-b-rebbi-simon» = true ∧
     inPassage «rabbi-tanchum-b-chanilai» = true ∧
     (words.drop 5).take 6 = ["כל", "המשחיר", "פניו", "על", "דברי", "תורה"]) ∧
    (reward e = true ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rebbi-yehudah-b-rebbi-simon» = true ∧
     inPassage «rabbi-tanchum-b-chanilai» = true ∧
     (words.drop 32).take 6 = ["כל", "המרעיב", "עצמו", "על", "דברי", "תורה"]) ∧
    (reward a = reward b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.BlackenedFaceForTorah
