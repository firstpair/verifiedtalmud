import VerifiedTalmud.Catalog
/-! 42a:10–12. The flag says whether the area is like a breached partition. It is like a partition breached into a forbidden place. -/
namespace Talmud.DrawnAfterHisObject
open Catalog

def paragraph10 : List String := ["שמא", "ימשך", "אחר", "חפצו"]
def paragraph11 : List String := ["באלפים", "מיהת", "ליטלטל", "כי", "אורחיה"]
def paragraph12 : List String := ["משום", "דהוי", "כמחיצה", "שנפרצה", "במלואה", "למקום", "האסור", "לה"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev permitted2630 (breached : Bool) : Bool := !breached

theorem textualCase  :
    ((words.drop 0).take 4 = ["שמא", "ימשך", "אחר", "חפצו"]) ∧
    (permitted2630 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 8 = ["משום", "דהוי", "כמחיצה", "שנפרצה", "במלואה", "למקום", "האסור", "לה"]) ∧
    (permitted2630 true = false ∧ permitted2630 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DrawnAfterHisObject
