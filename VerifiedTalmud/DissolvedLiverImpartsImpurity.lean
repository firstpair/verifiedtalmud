import VerifiedTalmud.Catalog
/-! 55a:19. The liver is the source of blood, so liver tissue counts as blood; volume is measured in eighths of a log. A quarter-log, two eighths, like blood; less does not. The Rav Kahana named in the English is not in the Hebrew of this paragraph. -/
namespace Talmud.DissolvedLiverImpartsImpurity
open Catalog

def words : List String := ["זכרותא", "דדמא", "כבדא", "כדרבי", "יצחק", "דאמר", "רבי", "יצחק", "כבד", "שנימוח", "מטמא", "ברביעית"]

abbrev impartsImpurity (eighthsOfLog : Nat) : Bool := decide (eighthsOfLog ≥ 2)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 5).take 3 = ["דאמר", "רבי", "יצחק"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 0).take 3 = ["זכרותא", "דדמא", "כבדא"]) ∧
    (impartsImpurity 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 8).take 4 = ["כבד", "שנימוח", "מטמא", "ברביעית"]) ∧
    (impartsImpurity 2 = true ∧ impartsImpurity 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DissolvedLiverImpartsImpurity
