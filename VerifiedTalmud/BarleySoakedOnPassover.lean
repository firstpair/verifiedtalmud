import VerifiedTalmud.Catalog
/-! 42a:11–12. True means the dough is permitted. Mar Zutra permits and Rav Ashi forbids. A true flag means the grains have split. -/
namespace Talmud.BarleySoakedOnPassover
open Catalog

def paragraph11 : List String := ["איבעיא", "להו", "עברה", "ולשה", "מהו", "מר", "זוטרא", "אמר", "מותר", "רב", "אשי", "אמר", "אסור"]
def paragraph12 : List String := ["אמר", "מר", "זוטרא", "מנא", "אמינא", "לה", "דתניא", "אין", "לותתין", "השעורין", "בפסח", "ואם", "לתת", "נתבקעו", "אסורים", "לא", "נתבקעו", "מותרין"]

def words : List String := paragraph11 ++ paragraph12
abbrev differ (first second : Bool) := first != second
abbrev permitted (split : Bool) := !split

def inPassage (p : Person) : Bool :=
  if p = «mar-zutra» then decide ((words.drop 5).take 2 = ["מר", "זוטרא"]) else
  if p = «rav-ashi» then decide ((words.drop 10).take 1 = ["אשי"]) else
  false

theorem textualCase (z a : Bool) :
    (inPassage «mar-zutra» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 2).take 3 = ["עברה", "ולשה", "מהו"]) ∧
    (differ z a = true ↔ z ≠ a) := by
  refine ⟨by decide, ?_⟩
  cases z <;> cases a <;> decide

theorem consequence (s : Bool) :
    (inPassage «mar-zutra» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 26).take 5 = ["נתבקעו", "אסורים", "לא", "נתבקעו", "מותרין"]) ∧
    (permitted s = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.BarleySoakedOnPassover
