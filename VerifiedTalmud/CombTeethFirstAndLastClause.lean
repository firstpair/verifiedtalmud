import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 43a:5–6. The first clause implies that two teeth left together make it impure. The last clause requires three. Two teeth suffice among the inner teeth; three are required among the outer ones. -/
namespace Talmud.CombTeethFirstAndLastClause
open Catalog

def paragraph5 : List String := ["מ\"ט", "אמר", "רב", "הונא", "בר", "מנוח", "משמיה", "דרב", "אידי", "בריה", "דרב", "איקא", "משום", "דקשיא", "רישא", "לסיפא", "דקתני", "של", "צמר", "שניטלו", "שיניו", "אחת", "מבינתים", "טהור", "הא", "נשתיירו", "בו", "שתים", "במקום", "אחד", "טמא", "והדר", "תני", "נשתיירו", "בו", "ג'", "טמא", "ג'", "אין", "שתים", "לא"]
def paragraph6 : List String := ["ומאי", "קושיא", "דלמא", "הא", "בגווייתא", "הא", "בברייתא"]

def words : List String := paragraph5 ++ paragraph6
abbrev firstClause (teethLeft : Nat) : Bool := decide (2 ≤ teethLeft)
abbrev lastClause (teethLeft : Nat) : Bool := decide (3 ≤ teethLeft)
abbrev impure (teethLeft : Nat) (outer : Bool) : Bool := if outer then decide (3 ≤ teethLeft) else decide (2 ≤ teethLeft)

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-manoah» then decide ((words.drop 3).take 3 = ["הונא", "בר", "מנוח"]) else
  if p = «rav-idi-b-rav-ika» then decide ((words.drop 8).take 4 = ["אידי", "בריה", "דרב", "איקא"]) else
  false

theorem textualCase  :
    (inPassage «rav-huna-b-manoah» = true ∧
     inPassage «rav-idi-b-rav-ika» = true ∧
     (words.drop 25).take 6 = ["נשתיירו", "בו", "שתים", "במקום", "אחד", "טמא"]) ∧
    (firstClause 2 = true ∧ lastClause 2 = false ∧ lastClause 3 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-huna-b-manoah» = true ∧
     inPassage «rav-idi-b-rav-ika» = true ∧
     (words.drop 44).take 4 = ["הא", "בגווייתא", "הא", "בברייתא"]) ∧
    (impure 2 false = true ∧ impure 2 true = false ∧ impure 3 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CombTeethFirstAndLastClause
