import VerifiedTalmud.Catalog
/-! 26a:21. Compare complete entry with counting only the body. Assume the lock of hair is the only part in dispute. Apply the whole-entry condition in Zeira’s analogy while leaving the body’s position unchanged. -/
namespace Talmud.JeremiahHairBoundary
open Catalog

def words : List String := ["בעא", "מיניה", "רבי", "ירמיה", "מרבי", "זירא", "הוא", "בפנים", "וציציתו", "בחוץ", "מהו", "אמר", "ליה", "לאו", "אמרת", "והביאום", "לה'", "עד", "שתבא", "כולה", "לפנים", "הכא", "נמי", "(שמות", "כח,", "מג)", "בבואם", "אל", "אהל", "מועד", "עד", "שיבא", "כולו", "לאהל", "מועד:"]

abbrev fullEntry (bodyInside hairInside : Bool) := bodyInside && hairInside

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 3).take 1 = ["ירמיה"]) else
  if p = «rav-zera» then decide ((words.drop 5).take 1 = ["זירא"]) else
  false

theorem textualCase (b h : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 2).take 8 = ["רבי", "ירמיה", "מרבי", "זירא", "הוא", "בפנים", "וציציתו", "בחוץ"] ∧
     (words.drop 30).take 5 = ["עד", "שיבא", "כולו", "לאהל", "מועד:"]) ∧
    (fullEntry b h ≠ b ↔ b = true ∧ h = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases h <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 17).take 4 = ["עד", "שתבא", "כולה", "לפנים"] ∧
     (words.drop 30).take 5 = ["עד", "שיבא", "כולו", "לאהל", "מועד:"]) ∧
    (fullEntry b false ≠ fullEntry b true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.JeremiahHairBoundary
