import VerifiedTalmud.Catalog
/-! 130a:1. The first flag says it is carried uncovered, the second that there is danger. Uncovered carrying is permitted in any case, so that all see it is for the mitzva. Only in time of danger, and then before witnesses; covered carrying without danger is not what Rabbi Eliezer allows. -/
namespace Talmud.ScalpelCarriedUncoveredOnShabbat
open Catalog

def words : List String := ["מתני׳", "רבי", "אליעזר", "אומר", "אם", "לא", "הביא", "כלי", "מע\"ש", "מביאו", "בשבת", "מגולה", "ובסכנה", "מכסהו", "ע\"פ", "עדים"]

abbrev permitted (uncovered danger : Bool) : Bool := uncovered || danger

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 1).take 3 = ["רבי", "אליעזר", "אומר"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 9).take 3 = ["מביאו", "בשבת", "מגולה"]) ∧
    (permitted true d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (u : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 12).take 2 = ["ובסכנה", "מכסהו"]) ∧
    (permitted false true = true ∧ permitted false false = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.ScalpelCarriedUncoveredOnShabbat
