import VerifiedTalmud.Catalog
/-! 12b:2–3. Pharaoh’s daughter is said to have gone down to cleanse herself of her father’s idols. He reads “walking” here as an expression of death. -/
namespace Talmud.PharaohsDaughterWashes
open Catalog

def paragraph2 : List String := ["ותרד", "בת", "פרעה", "לרחוץ", "על", "היאור", "א\"ר", "יוחנן", "משום", "ר'", "שמעון", "בן", "יוחי", "מלמד", "שירדה", "לרחוץ", "מגלולי", "אביה", "וכן", "הוא", "אומר", "(ישעיהו", "ד,", "ד)", "אם", "רחץ", "ה'", "את", "צואת", "בנות", "ציון", "וגו'"]
def paragraph3 : List String := ["ונערותיה", "הולכות", "וגו'", "א\"ר", "יוחנן", "אין", "הליכה", "זו", "אלא", "לשון", "מיתה", "וכן", "הוא", "אומר", "(בראשית", "כה,", "לב)", "הנה", "אנכי", "הולך", "למות"]

def words : List String := paragraph2 ++ paragraph3
abbrev inNameOf (p : Person) : Option Person := if p = «rabbi-yochanan-b-napacha» then some «shimon-bar-yochai» else none
abbrev renounced (p : Person) : Bool := if p = «pharaohs-daughter» then true else false
abbrev survived (walking : Bool) := !walking

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 7).take 1 = ["יוחנן"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 10).take 3 = ["שמעון", "בן", "יוחי"]) else
  if p = «pharaohs-daughter» then decide ((words.drop 1).take 2 = ["בת", "פרעה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «pharaohs-daughter» = true ∧
     (words.drop 13).take 5 = ["מלמד", "שירדה", "לרחוץ", "מגלולי", "אביה"]) ∧
    (inNameOf «rabbi-yochanan-b-napacha» = some «shimon-bar-yochai» ∧ renounced «pharaohs-daughter» = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «pharaohs-daughter» = true ∧
     (words.drop 37).take 6 = ["אין", "הליכה", "זו", "אלא", "לשון", "מיתה"]) ∧
    (survived w = false ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.PharaohsDaughterWashes
