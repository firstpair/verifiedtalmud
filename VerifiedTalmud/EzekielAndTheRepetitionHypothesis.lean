import VerifiedTalmud.Catalog
/-! 81a:8. Model the argument that a mere review by Ezekiel would preserve the formulation used by Moses. The test excludes mere repetition on divergent wording. Agreement alone leaves both hypotheses available. -/
namespace Talmud.EzekielAndTheRepetitionHypothesis
open Catalog

def words : List String := ["א\"כ", "מאי", "קמ\"ל", "יחזקאל", "דילמא", "תורה", "קא", "מהדר", "א\"כ", "איבעי", "ליה", "לאהדורה", "כי", "היכי", "דאהדרה", "משה", "רבינו"]

abbrev comparison := [«ezekiel»,«moses»]
abbrev compatible (repeatOnly sameLanguage : Bool) := !repeatOnly || sameLanguage

def inPassage (p : Person) : Bool :=
  if p = «ezekiel» then decide ((words.drop 3).take 1 = ["יחזקאל"]) else
  if p = «moses» then decide ((words.drop 15).take 2 = ["משה", "רבינו"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «ezekiel» = true ∧
     inPassage «moses» = true ∧
     (words.drop 1).take 7 = ["מאי", "קמ\"ל", "יחזקאל", "דילמא", "תורה", "קא", "מהדר"] ∧
     (words.drop 12).take 5 = ["כי", "היכי", "דאהדרה", "משה", "רבינו"]) ∧
    (comparison.Nodup ∧ compatible true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (r : Bool) :
    (inPassage «ezekiel» = true ∧
     inPassage «moses» = true ∧
     (words.drop 9).take 8 = ["איבעי", "ליה", "לאהדורה", "כי", "היכי", "דאהדרה", "משה", "רבינו"]) ∧
    (compatible r true = true ∧ compatible r false = !r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.EzekielAndTheRepetitionHypothesis
