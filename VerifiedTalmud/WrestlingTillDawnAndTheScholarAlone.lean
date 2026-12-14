import VerifiedTalmud.Catalog
/-! 91a:23. A Torah scholar should not go out alone at night; the second flag marks night. He was alone and it was before dawn; the first flag marks being alone. -/
namespace Talmud.WrestlingTillDawnAndTheScholarAlone
open Catalog

def words : List String := ["(בראשית", "לב,", "כה)", "ויאבק", "איש", "עמו", "עד", "עלות", "השחר", "אמר", "רבי", "יצחק", "מכאן", "לת\"ח", "שלא", "יצא", "יחידי", "בלילה", "רבי", "אבא", "בר", "כהנא", "אמר", "מהכא"]

abbrev goesOutAlone (scholar night : Bool) := !(scholar && night)
abbrev attacked (alone dark : Bool) := alone && dark

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 9).take 4 = ["אמר", "רבי", "יצחק", "מכאן"]) else
  if p = «rebbi-abba-b-kahana» then decide ((words.drop 19).take 4 = ["אבא", "בר", "כהנא", "אמר"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     inPassage «rebbi-abba-b-kahana» = true ∧
     (words.drop 14).take 4 = ["שלא", "יצא", "יחידי", "בלילה"]) ∧
    (goesOutAlone true n = !n) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     inPassage «rebbi-abba-b-kahana» = true ∧
     (words.drop 3).take 6 = ["ויאבק", "איש", "עמו", "עד", "עלות", "השחר"]) ∧
    (attacked true d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.WrestlingTillDawnAndTheScholarAlone
