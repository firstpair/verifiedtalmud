import VerifiedTalmud.Catalog
/-! 60b:7. The Rabbis, who dispute Rabbi Shimon, read it as keeping them as slaves and maidservants. The flag marks the Rabbis’ reading. The Gemara objects that then a girl of three years and a day should also be included. The model checks the age bound. -/
namespace Talmud.SlavesAndMaidservantsFromMidian
open Catalog

def words : List String := ["ורבנן", "לעבדים", "ולשפחות", "אי", "הכי", "בת", "שלש", "שנים", "ויום", "אחד", "נמי"]

abbrev keptAs (rabbis : Bool) : String := if rabbis then "slaves" else "wives"
abbrev minAge (years : Nat) : Bool := decide (years ≥ 3)

theorem textualCase  :
    ((words.drop 0).take 3 = ["ורבנן", "לעבדים", "ולשפחות"]) ∧
    (keptAs true = "slaves" ∧ keptAs false = "wives") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 8 = ["אי", "הכי", "בת", "שלש", "שנים", "ויום", "אחד", "נמי"]) ∧
    (minAge 3 = true ∧ minAge 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SlavesAndMaidservantsFromMidian
