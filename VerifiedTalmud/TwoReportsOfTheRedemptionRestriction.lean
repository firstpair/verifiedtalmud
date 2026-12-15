import VerifiedTalmud.Catalog
/-! 108b:13–15. Represent ram and lamb by opposite Boolean values. Hold redemption after blemish fixed and test the prohibition on changing type. Use the aligned explanation of a change affecting the meal offering. The separate unblemished case is attributed to the Rabbis. -/
namespace Talmud.TwoReportsOfTheRedemptionRestriction
open Catalog

def paragraph13 : List String := ["והתנן", "איל", "זה", "עולה", "ונסתאב", "רצה", "יביא", "בדמיו", "כבש", "כבש", "זה", "עולה", "ונסתאב", "יביא", "בדמיו", "איל", "ורבי", "אוסר"]
def paragraph14 : List String := ["תרי", "תנאי", "ואליבא", "דרבי"]
def paragraph15 : List String := ["ובטהורים", "עגל", "והביא", "פר", "כבש", "והביא", "איל", "יצא", "סתמא", "כרבנן:"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev strict (changed : Bool) := changed
abbrev narrower (changed affectsMeal : Bool) := changed && affectsMeal

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 16).take 1 = ["ורבי"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 1).take 8 = ["איל", "זה", "עולה", "ונסתאב", "רצה", "יביא", "בדמיו", "כבש"] ∧
     (words.drop 9).take 9 = ["כבש", "זה", "עולה", "ונסתאב", "יביא", "בדמיו", "איל", "ורבי", "אוסר"]) ∧
    (strict (a != b) = strict (b != a) ∧ strict (a != !a) = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (c m : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 18).take 4 = ["תרי", "תנאי", "ואליבא", "דרבי"] ∧
     (words.drop 30).take 2 = ["סתמא", "כרבנן:"]) ∧
    (strict c ≠ narrower c m ↔ c = true ∧ m = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases m <;> decide

end Talmud.TwoReportsOfTheRedemptionRestriction
