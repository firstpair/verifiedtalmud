import VerifiedTalmud.Catalog
/-! 32a:1–2. Count the space above and the space below. The flag records that the ruling like Rabbi Shimon ben Elazar concerns open sections. The first name is abbreviated in the text. -/
namespace Talmud.MezuzahOpenSections
open Catalog

def paragraph1 : List String := ["ועושה", "ריוח", "מלמעלה", "וריוח", "מלמטה", "ועושה", "פרשיותיה", "פתוחות", "אמרתי", "לו", "רבי", "מה", "טעם", "אמר", "לי", "הואיל", "ואין", "סמוכות", "מן", "התורה"]
def paragraph2 : List String := ["ואמר", "רב", "חננאל", "אמר", "רב", "הלכה", "כר\"ש", "בן", "אלעזר", "מאי", "לאו", "אפתוחות"]

def words : List String := paragraph1 ++ paragraph2
abbrev follows (opened : Bool) := opened

def inPassage (p : Person) : Bool :=
  if p = «rav-chananel» then decide ((words.drop 22).take 1 = ["חננאל"]) else
  if p = «rav» then decide ((words.drop 23).take 3 = ["אמר", "רב", "הלכה"]) else
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 27).take 2 = ["בן", "אלעזר"]) else
  false

theorem textualCase (top bottom : Nat) :
    (inPassage «rav-chananel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 0).take 5 = ["ועושה", "ריוח", "מלמעלה", "וריוח", "מלמטה"]) ∧
    (top = 1 → bottom = 1 → top + bottom = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (o : Bool) :
    (inPassage «rav-chananel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 29).take 3 = ["מאי", "לאו", "אפתוחות"]) ∧
    (follows o = true ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.MezuzahOpenSections
