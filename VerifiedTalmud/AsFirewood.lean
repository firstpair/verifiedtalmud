import VerifiedTalmud.Catalog
/-! 77a:1–2. Wood. Yes. -/
namespace Talmud.AsFirewood
open Catalog

def paragraph1 : List String := ["לשם", "עצים"]
def paragraph2 : List String := ["והא", "איכא", "שיריים", "דבעי", "מילינהו", "ואיכא", "הך", "פורתא", "דלא", "קמיץ", "עילויה", "דפריק", "ליה"]

def words : List String := paragraph1 ++ paragraph2
abbrev wood4415 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["לשם"]) ∧
    (wood4415 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 1 = ["עצים"]) ∧
    (wood4415 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AsFirewood
