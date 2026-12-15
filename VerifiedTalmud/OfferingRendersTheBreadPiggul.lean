import VerifiedTalmud.Catalog
/-! 15a:7–8. Intent on the thanks offering renders it and its loaves piggul; intent on the loaves renders only the loaves piggul. The flags mark improper intent on the offering and on the loaves. The same holds for the lambs: improper intent on the lambs renders the loaves piggul whatever was intended about the loaves. -/
namespace Talmud.OfferingRendersTheBreadPiggul
open Catalog

def paragraph7 : List String := ["מתני׳", "התודה", "מפגלת", "את", "הלחם", "והלחם", "אינו", "מפגל", "את", "התודה", "כיצד", "שחט", "את", "התודה", "לאכול", "ממנה", "למחר", "היא", "והלחם", "מפוגלין", "לאכול", "מן", "הלחם", "למחר", "הלחם", "מפוגל", "והתודה", "אינה", "מפוגלת"]
def paragraph8 : List String := ["הכבשים", "מפגלין", "את", "הלחם", "והלחם", "אינו", "מפגל", "את", "הכבשים", "כיצד", "השוחט", "את", "הכבשים", "לאכול", "מהן", "למחר", "הם", "והלחם", "מפוגלין", "לאכול", "את", "הלחם", "למחר", "הלחם", "מפוגל", "והכבשים", "אינן", "מפוגלין:"]

def words : List String := paragraph7 ++ paragraph8
abbrev breadPiggul (intentOnOffering intentOnBread : Bool) : Bool := intentOnOffering || intentOnBread
abbrev offeringPiggul (intentOnOffering intentOnBread : Bool) : Bool := intentOnOffering

theorem textualCase  :
    ((words.drop 1).take 4 = ["התודה", "מפגלת", "את", "הלחם"]) ∧
    (breadPiggul true false = true ∧ offeringPiggul false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    ((words.drop 29).take 4 = ["הכבשים", "מפגלין", "את", "הלחם"]) ∧
    (breadPiggul true b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.OfferingRendersTheBreadPiggul
