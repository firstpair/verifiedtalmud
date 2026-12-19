import VerifiedTalmud.Catalog
/-! 92a:1. Takes bar. Wrapped around. -/
namespace Talmud.ThreadedPurseCarried
open Catalog

def words : List String := ["דאי", "בעי", "מפקע", "ליה", "ושקיל", "בנסכא", "וכיון", "דאיכא", "שנצין", "מפיק", "ליה", "עד", "פומיה", "ושרי", "ושקיל", "ושנצין", "אגידי", "מגואי", "דליכא", "שנצין", "ואיבעית", "אימא", "דאית", "ליה", "ומכרכי", "עילויה"]

abbrev permitted4744 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 6 = ["דאי", "בעי", "מפקע", "ליה", "ושקיל", "בנסכא"]) ∧
    (permitted4744 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 20).take 6 = ["ואיבעית", "אימא", "דאית", "ליה", "ומכרכי", "עילויה"]) ∧
    (permitted4744 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreadedPurseCarried
