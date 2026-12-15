import VerifiedTalmud.Catalog
/-! 50b:6–7. The first flag marks the one who separated it, the second the owner whose produce was exempted. The discretion belongs to the separator. Whether they gain atonement through the bull as a fixed group or as an indeterminate collection. In the fixed case the model counts every brother as atoned. -/
namespace Talmud.TerumaForAnotherAndTheBrothersAtonement
open Catalog

def paragraph6 : List String := ["והתורם", "משלו", "על", "של", "חבירו", "טובת", "הנאה", "שלו"]
def paragraph7 : List String := ["לעולם", "פשיטא", "ליה", "דבתר", "מתכפר", "אזלינן", "והכי", "קא", "מיבעיא", "ליה", "אחיו", "הכהנים", "בקביעותא", "מתכפרי", "או", "דילמא", "בקופיא", "מתכפרי"]

def words : List String := paragraph6 ++ paragraph7
abbrev chooserOfPriest (separator owner : Bool) : Bool := separator && !owner
abbrev atonedFixed (fixed : Bool) (brothers : Nat) : Nat := if fixed then brothers else 0

theorem textualCase (o : Bool) :
    ((words.drop 0).take 8 = ["והתורם", "משלו", "על", "של", "חבירו", "טובת", "הנאה", "שלו"]) ∧
    (chooserOfPriest true false = true ∧ chooserOfPriest false o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (n : Nat) :
    ((words.drop 18).take 4 = ["אחיו", "הכהנים", "בקביעותא", "מתכפרי"]) ∧
    (atonedFixed true n = n ∧ atonedFixed false n = 0) := by
  refine ⟨by decide, ?_⟩
  simp [atonedFixed]

end Talmud.TerumaForAnotherAndTheBrothersAtonement
