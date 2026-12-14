import VerifiedTalmud.Catalog
/-! 71a:4–5. The first flag marks that the verse implies a stage not fit for the sickle; the second marks the Gemara’s reply that this stage is fodder grass (שחת), which defeats the proof. Plain Rabbi Yitzḥak is identified with the catalog’s rabbi-yitzhak, as in earlier rounds. The first flag marks that the verse implies grain unable to stand; the second marks the Gemara’s reply that such grain is marsh growth (אגם), so the proof fails here too. -/
namespace Talmud.SickleAndStandingGrainForTheOmer
open Catalog

def paragraph4 : List String := ["אלא", "אמר", "שמואל", "(דברים", "טז,", "ט)", "מהחל", "חרמש", "לאו", "מכלל", "דאיכא", "דלאו", "בר", "חרמש", "דלאו", "בר", "חרמש", "ולעולם", "שחת"]
def paragraph5 : List String := ["אמר", "רבי", "יצחק", "קמה", "לאו", "מכלל", "דלאו", "בר", "קמה", "דלאו", "בר", "קמה", "ולעולם", "אגם"]

def words : List String := paragraph4 ++ paragraph5
abbrev sickleProves (impliesUnfitStage rejectionNamesFodder : Bool) := impliesUnfitStage && !rejectionNamesFodder
abbrev standingProves (impliesUnfitStage rejectionNamesReeds : Bool) := impliesUnfitStage && !rejectionNamesReeds

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 3 = ["אלא", "אמר", "שמואל"]) else
  if p = «rabbi-yitzhak» then decide ((words.drop 19).take 4 = ["אמר", "רבי", "יצחק", "קמה"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     (words.drop 6).take 8 = ["מהחל", "חרמש", "לאו", "מכלל", "דאיכא", "דלאו", "בר", "חרמש"]) ∧
    (sickleProves v true = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (r : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     (words.drop 22).take 11 = ["קמה", "לאו", "מכלל", "דלאו", "בר", "קמה", "דלאו", "בר", "קמה", "ולעולם", "אגם"]) ∧
    (standingProves true r = !r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.SickleAndStandingGrainForTheOmer
