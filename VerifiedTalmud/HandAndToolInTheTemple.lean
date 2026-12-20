import VerifiedTalmud.Catalog
import VerifiedTalmud.RestorationInTheTemple
/-! 103a:6. For the mishna’s comparison substitute use of an implement for initial work in the preceding rule. Only the Temple case without an implement passes. This is a comparison of the wording. Compare hand versus tool and dry versus moist as alternative criteria in the discussion involving Rabbi Elazar. The report leaves the individual explanations unattributed. The pair records the criteria separately. -/
namespace Talmud.HandAndToolInTheTemple
open Catalog

def words : List String := ["מתני׳", "חותכין", "יבלת", "במקדש", "אבל", "לא", "במדינה", "ואם", "בכלי", "כאן", "וכאן", "אסור:"]
def context103ap8 : List String := ["רבי", "אלעזר", "ורבי", "יוסי)", "(בן)", "חנינא", "חד", "אמר", "הא", "והא", "בלחה", "ולא", "קשיא", "כאן", "ביד", "כאן", "בכלי"]
def context103ap9 : List String := ["וחד", "אמר", "הא", "והא", "ביד", "ולא", "קשיא", "הא", "בלחה", "הא", "ביבישה"]


def permitted (temple tool : Bool) := RestorationInTheTemple.restore temple tool
def contrast (useTool moist : Bool) := (!useTool, !moist)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((context103ap8.drop 0).take 2 = ["רבי", "אלעזר"]) else
  false

theorem instrument (t tool : Bool) :
    ((words.drop 1).take 11 = ["חותכין", "יבלת", "במקדש", "אבל", "לא", "במדינה", "ואם", "בכלי", "כאן", "וכאן", "אסור:"]) ∧
    (permitted t tool = true ↔ t = true ∧ tool = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases tool <;> decide

theorem alternatives (u m : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (context103ap8.drop 13).take 4 = ["כאן", "ביד", "כאן", "בכלי"] ∧
     (context103ap9.drop 7).take 4 = ["הא", "בלחה", "הא", "ביבישה"] ∧
     (words.drop 7).take 5 = ["ואם", "בכלי", "כאן", "וכאן", "אסור:"]) ∧
    (((contrast u m).1 ≠ (contrast u m).2 ↔ u ≠ m) ∧ permitted true u = (contrast u m).1) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases m <;> decide

end Talmud.HandAndToolInTheTemple
