import VerifiedTalmud.Catalog
/-! 157a:3–4. Earlier death has a smaller time. The competing claims posit strict order. The coordinates are the father’s heirs and the creditors, respectively. -/
namespace Talmud.DeathOrderAndThePresumptionOfPossession
open Catalog

def paragraph3 : List String := ["מתני׳", "נפל", "הבית", "עליו", "ועל", "אביו", "או", "עליו", "ועל", "מורישיו", "והיתה", "עליו", "כתובת", "אשה", "ובעל", "חוב", "יורשי", "האב", "אומרים", "הבן", "מת", "ראשון", "ואח\"כ", "מת", "האב", "ובעלי", "החוב", "אומרים", "האב", "מת", "ראשון", "ואח\"כ", "מת", "הבן"]
def paragraph4 : List String := ["ב\"ש", "אומרים", "יחלוקו", "ובית", "הלל", "אומרים", "נכסים", "בחזקתן:"]

def words : List String := paragraph3 ++ paragraph4
abbrev passes (father son : Nat) := father < son
abbrev division53 (half : Nat) := (half,half)
abbrev retained53 (half : Nat) := (2*half,0)

theorem textualCase (s f : Nat) :
    ((words.drop 16).take 9 = ["יורשי", "האב", "אומרים", "הבן", "מת", "ראשון", "ואח\"כ", "מת", "האב"] ∧
     (words.drop 25).take 9 = ["ובעלי", "החוב", "אומרים", "האב", "מת", "ראשון", "ואח\"כ", "מת", "הבן"]) ∧
    (s < f → ¬ passes f s) := by
  refine ⟨by decide, ?_⟩
  unfold passes
  omega

theorem consequence (h : Nat) :
    ((words.drop 34).take 8 = ["ב\"ש", "אומרים", "יחלוקו", "ובית", "הלל", "אומרים", "נכסים", "בחזקתן:"]) ∧
    (division53 h = retained53 h ↔ h = 0) := by
  refine ⟨by decide, ?_⟩
  simp [division53, retained53] <;> omega

end Talmud.DeathOrderAndThePresumptionOfPossession
