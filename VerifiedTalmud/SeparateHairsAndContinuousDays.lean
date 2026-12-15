import VerifiedTalmud.Catalog
/-! 7a:9–12. Model positive counts as one plus n. Rabbah treats hairs as separate units and day and night as parts of continuous time. Hold the express single vow fixed and vary the proposed division into units for a ten-unit measure. -/
namespace Talmud.SeparateHairsAndContinuousDays
open Catalog

def paragraph9 : List String := ["רבה", "אמר", "שאני", "שערות", "הואיל", "ומובדלות", "זו", "מזו"]
def paragraph10 : List String := ["גבי", "יומי", "נמי", "הא", "כתיב", "(בראשית", "א,", "ה)", "ויהי", "ערב", "ויהי", "בקר", "יום", "אחד"]
def paragraph11 : List String := ["התם", "לאו", "דמפסקי", "מהדדי", "הוא", "מאי", "קאמר", "יממא", "וליליא", "חד", "יומא", "הוא", "ולעולם", "לא", "מפסקי", "מהדדי"]
def paragraph12 : List String := ["רבא", "אמר", "למה", "לך", "אקשויי", "כולי", "האי", "שאני", "התם", "דהא", "קתני", "הריני", "נזיר", "אחת:"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12
abbrev vows (separate explicitOne : Bool) (extra : Nat) := if separate && !explicitOne then extra + 1 else 1

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 0).take 1 = ["רבה"]) else
  if p = «rava» then decide ((words.drop 38).take 1 = ["רבא"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rava» = true ∧
     (words.drop 0).take 8 = ["רבה", "אמר", "שאני", "שערות", "הואיל", "ומובדלות", "זו", "מזו"] ∧
     (words.drop 29).take 9 = ["יממא", "וליליא", "חד", "יומא", "הוא", "ולעולם", "לא", "מפסקי", "מהדדי"]) ∧
    (vows false false n = 1 ∧ (1 < vows true false n ↔ 0 < n)) := by
  refine ⟨by decide, ?_⟩
  simp [vows] <;> omega

theorem consequence (s : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rava» = true ∧
     (words.drop 38).take 7 = ["רבא", "אמר", "למה", "לך", "אקשויי", "כולי", "האי"] ∧
     (words.drop 49).take 3 = ["הריני", "נזיר", "אחת:"]) ∧
    (vows s true 9 = 1) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SeparateHairsAndContinuousDays
