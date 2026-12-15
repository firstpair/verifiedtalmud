import VerifiedTalmud.Catalog
/-! 103a:2. The busy employer explains why the worker claiming wages swears to collect. The renter claiming prior payment swears in defense, reversing the role relative to the wage case. -/
namespace Talmud.OathsOfLaborerAndRenter
open Catalog

def words : List String := ["שכיר", "הוא", "דרמו", "רבנן", "שבועה", "עליה", "משום", "דבעל", "הבית", "טרוד", "בפועליו", "אבל", "הכא", "שוכר", "מהימן", "בשבועה"]

inductive Party where | claimant | payer deriving DecidableEq
abbrev swears (labor : Bool) := if labor then Party.claimant else Party.payer

theorem textualCase  :
    ((words.drop 0).take 11 = ["שכיר", "הוא", "דרמו", "רבנן", "שבועה", "עליה", "משום", "דבעל", "הבית", "טרוד", "בפועליו"]) ∧
    (swears true = .claimant) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 5 = ["אבל", "הכא", "שוכר", "מהימן", "בשבועה"]) ∧
    (swears false = .payer ∧ swears false ≠ swears true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OathsOfLaborerAndRenter
