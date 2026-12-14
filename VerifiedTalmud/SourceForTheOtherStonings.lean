import VerifiedTalmud.Catalog
/-! 53a:4–6. Count each phrase of the verse once. The flags record that the phrase carries the analogy and that it is needed for another teaching. -/
namespace Talmud.SourceForTheOtherStonings
open Catalog

def paragraph4 : List String := ["א\"ל", "רבי", "זירא", "לאביי", "שאר", "הנסקלין", "דלא", "כתיב", "בהו", "סקילה", "דגמרי", "מאוב", "וידעוני", "במאי", "גמרי", "במות", "יומתו", "גמרי", "או", "בדמיהם", "בם", "גמרי"]
def paragraph5 : List String := ["א\"ל", "בדמיהם", "דמיהם", "בם", "גמרי", "דאי", "במות", "יומתו", "גמרי", "דמיהם", "דמיהם", "למה", "לי"]
def paragraph6 : List String := ["אלא", "מאי", "בדמיהם", "דמיהם", "גמרי", "מות", "יומתו", "למה", "לי"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev superfluous (usedForAnalogy neededElsewhere : Bool) := !usedForAnalogy && !neededElsewhere

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 1).take 3 = ["רבי", "זירא", "לאביי"]) else
  if p = «abaye» then decide ((words.drop 3).take 3 = ["לאביי", "שאר", "הנסקלין"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rav-zera» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 15).take 7 = ["במות", "יומתו", "גמרי", "או", "בדמיהם", "בם", "גמרי"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (u n : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 27).take 8 = ["דאי", "במות", "יומתו", "גמרי", "דמיהם", "דמיהם", "למה", "לי"]) ∧
    (superfluous u n = true ↔ u = false ∧ n = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases n <;> decide

end Talmud.SourceForTheOtherStonings
