import VerifiedTalmud.Catalog
/-! 10a:23. Identify the interpreter and isolate the opening word. The proposed replacement occurs beyond this paragraph. Compare the two occurrences on this side of the page boundary only. -/
namespace Talmud.TheRepeatedReadingCueInSotah
open Catalog

def words : List String := ["ויקרא", "שם", "בשם", "ה'", "אל", "עולם", "אמר", "ריש", "לקיש", "אל", "תיקרי", "ויקרא"]

abbrev interpreter := «rabbi-shimon-b-lakish»
abbrev opening := words.take 1
abbrev cue := words.reverse.take 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 7).take 2 = ["ריש", "לקיש"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 0).take 6 = ["ויקרא", "שם", "בשם", "ה'", "אל", "עולם"] ∧
     (words.drop 6).take 3 = ["אמר", "ריש", "לקיש"]) ∧
    (interpreter = «rabbi-shimon-b-lakish» ∧ opening = ["ויקרא"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 9).take 3 = ["אל", "תיקרי", "ויקרא"]) ∧
    (cue = opening ∧ (words.filter (· == "ויקרא")).length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheRepeatedReadingCueInSotah
