import VerifiedTalmud.Catalog
/-! 36a:1–2. Level 0 is a permitted woman, 1 a simple prohibition, 2 excision and 3 a court-imposed death penalty. On the first version only levels 2 and 3 are excluded. On the second version a simple prohibition is also excluded. His first name is abbreviated in the text. -/
namespace Talmud.FineForForbiddenRelatives
open Catalog

def paragraph1 : List String := ["עריות", "ממש", "שניות", "מדברי", "סופרים", "כיון", "דמדאורייתא", "חזיא", "ליה", "אמאי", "אין", "להן", "קנס", "אלא", "עריות", "חייבי", "מיתות", "בית", "דין", "שניות", "חייבי", "כריתות", "אבל", "חייבי", "לאוין", "יש", "להן", "קנס", "ומני", "שמעון", "התימני", "היא"]
def paragraph2 : List String := ["איכא", "דאמרי", "עריות", "חייבי", "מיתות", "ב\"ד", "וחייבי", "כריתות", "שניות", "חייבי", "לאוין", "מני", "ר\"ש", "בן", "מנסיא", "היא:"]

def words : List String := paragraph1 ++ paragraph2
abbrev fine (strictVersion : Bool) (level : Nat) : Bool := if strictVersion then level = 0 else level ≤ 1

def inPassage (p : Person) : Bool :=
  if p = «shimon-hatimni» then decide ((words.drop 29).take 2 = ["שמעון", "התימני"]) else
  if p = «rabbi-shimon-b-menasya» then decide ((words.drop 45).take 2 = ["בן", "מנסיא"]) else
  false

theorem textualCase  :
    (inPassage «shimon-hatimni» = true ∧
     inPassage «rabbi-shimon-b-menasya» = true ∧
     (words.drop 22).take 6 = ["אבל", "חייבי", "לאוין", "יש", "להן", "קנס"]) ∧
    (fine false 1 = true ∧ fine false 2 = false ∧ fine false 3 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shimon-hatimni» = true ∧
     inPassage «rabbi-shimon-b-menasya» = true ∧
     (words.drop 40).take 3 = ["שניות", "חייבי", "לאוין"]) ∧
    (fine true 1 = false ∧ fine true 0 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FineForForbiddenRelatives
