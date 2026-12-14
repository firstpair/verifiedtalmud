import VerifiedTalmud.Catalog
/-! 59a:1. The rite said “in the evening” as well as “in the afternoon” comes after the rite said only “in the afternoon”; the first flag is the Paschal lamb’s “evening”, the second the other rite’s. No: a rite without “in the evening” is never placed after the other. -/
namespace Talmud.PaschalLambAfterTheDailyOffering
open Catalog

def words : List String := ["יאוחר", "דבר", "שנאמר", "בו", "בערב", "ובין", "הערבים", "לדבר", "שלא", "נאמר", "בו", "בערב", "אלא", "בין", "הערבים", "בלבד"]

abbrev after (saidEvening otherSaidEvening : Bool) : Bool := saidEvening && !otherSaidEvening

theorem textualCase (b : Bool) :
    ((words.drop 0).take 7 = ["יאוחר", "דבר", "שנאמר", "בו", "בערב", "ובין", "הערבים"]) ∧
    (after true b = !b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    ((words.drop 7).take 9 = ["לדבר", "שלא", "נאמר", "בו", "בערב", "אלא", "בין", "הערבים", "בלבד"]) ∧
    (after false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.PaschalLambAfterTheDailyOffering
