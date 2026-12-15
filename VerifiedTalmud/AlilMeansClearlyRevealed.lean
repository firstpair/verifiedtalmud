import VerifiedTalmud.Catalog
/-! 21b:10. A clear, revealed sighting of the moon. The flags mark a sighting described as alil and a dim sighting. “Pure silver, refined in a crucible (alil) to the earth, purified seven times”: refining reveals the silver, which counts as refined after seven rounds. -/
namespace Talmud.AlilMeansClearlyRevealed
open Catalog

def words : List String := ["גמ׳", "מאי", "משמע", "דהאי", "עליל", "לישנא", "דמיגלי", "הוא", "א\"ר", "אבהו", "אמר", "קרא", "(תהלים", "יב,", "ז)", "אמרות", "ה'", "אמרות", "טהורות", "כסף", "צרוף", "בעליל", "לארץ", "מזוקק", "שבעתים"]

abbrev clearlySeen (alil dim : Bool) : Bool := alil && !dim
abbrev refined (rounds : Nat) : Bool := decide (7 ≤ rounds)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 9).take 1 = ["אבהו"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 5).take 3 = ["לישנא", "דמיגלי", "הוא"]) ∧
    (clearlySeen true false = true ∧ clearlySeen true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 21).take 4 = ["בעליל", "לארץ", "מזוקק", "שבעתים"]) ∧
    (refined 7 = true ∧ refined 6 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AlilMeansClearlyRevealed
