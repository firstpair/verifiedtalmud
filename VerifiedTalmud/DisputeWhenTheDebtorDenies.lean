import VerifiedTalmud.Catalog
/-! 14a:1. The first flag marks that the debtor admits the debt, the second Rabbi Elazar’s view. He places the dispute only where the debtor does not admit it; plain Rabbi Elazar of the Amoraim is taken as Rabbi Elazar ben Pedat. The flags are as above. Both elements follow from that single reason; without Rabbi Elazar’s limitation the dispute would apply whether or not the debtor admits. -/
namespace Talmud.DisputeWhenTheDebtorDenies
open Catalog

def words : List String := ["חדא", "הוא", "דחד", "טעם", "הוא", "דמשום", "דקאמר", "רבי", "אלעזר", "מחלוקת", "בשאין", "חייב", "מודה", "הוא", "מתרץ", "הכי"]

abbrev disputeApplies (debtorAdmits followsElazar : Bool) : Bool := !followsElazar || !debtorAdmits

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 6).take 3 = ["דקאמר", "רבי", "אלעזר"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 9).take 4 = ["מחלוקת", "בשאין", "חייב", "מודה"]) ∧
    (disputeApplies a true = !a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 0).take 5 = ["חדא", "הוא", "דחד", "טעם", "הוא"]) ∧
    (disputeApplies a false = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.DisputeWhenTheDebtorDenies
