import VerifiedTalmud.Catalog
/-! 87b:7–9. The first flag marks that the airspace counts as the altar, the second an intention to take the bird down and bring it up again. Pinching in the airspace is then already on the altar, and a plain intention to burn it later cannot disqualify it. The objector, written רבא בר רב חנן, is left unnamed. The flags are as before. Rav Shimi bar Ashi finds a case: he pinches it intending to take it down and bring it up and burn it the next day. -/
namespace Talmud.PinchingInTheAltarAirspace
open Catalog

def paragraph7 : List String := ["מתקיף", "לה", "רבא", "בר", "רב", "חנן", "ואי", "אמרת", "אויר", "מזבח", "כמזבח", "דמי", "עולת", "העוף", "דפסלה", "במחשבה", "היכי", "משכחת", "לה"]
def paragraph8 : List String := ["הא", "קלטה", "מזבח"]
def paragraph9 : List String := ["מתקיף", "לה", "רב", "שימי", "בר", "אשי", "אלמה", "לא", "משכחת", "לה", "כגון", "דאמר", "הריני", "מולקה", "על", "מנת", "להורידה", "למחר", "ולהעלותה", "ולהקטירה"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev disqualifiablePlan (airIsAltar plansToDescend : Bool) : Bool := !airIsAltar || plansToDescend

def inPassage (p : Person) : Bool :=
  if p = «rav-shimi-b-ashi» then decide ((words.drop 24).take 4 = ["רב", "שימי", "בר", "אשי"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-shimi-b-ashi» = true ∧
     (words.drop 12).take 7 = ["עולת", "העוף", "דפסלה", "במחשבה", "היכי", "משכחת", "לה"]) ∧
    (disqualifiablePlan true false = false ∧ disqualifiablePlan false d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-shimi-b-ashi» = true ∧
     (words.drop 36).take 6 = ["על", "מנת", "להורידה", "למחר", "ולהעלותה", "ולהקטירה"]) ∧
    (disqualifiablePlan a true = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.PinchingInTheAltarAirspace
