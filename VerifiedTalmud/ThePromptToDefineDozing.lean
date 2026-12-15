import VerifiedTalmud.Catalog
/-! 12a:12. Separate the two-word interrogative from the state to be defined. The page ends with the attribution. The criteria for dozing follow elsewhere. -/
namespace Talmud.ThePromptToDefineDozing
open Catalog

def words : List String := ["היכי", "דמי", "מתנמנם", "אמר", "רב", "אשי"]

abbrev prompt := words.take 3
abbrev response := words.drop 3

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 4).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 0).take 3 = ["היכי", "דמי", "מתנמנם"]) ∧
    (prompt.take 2 = ["היכי","דמי"] ∧ prompt.drop 2 = ["מתנמנם"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 3).take 3 = ["אמר", "רב", "אשי"]) ∧
    (response = ["אמר","רב","אשי"] ∧ response.drop 3 = []) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThePromptToDefineDozing
