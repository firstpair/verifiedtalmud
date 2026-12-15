import VerifiedTalmud.Catalog
/-! 102a:12. The flags mark a dispute recorded first and an anonymous mishna after it. Then the halakha follows the anonymous mishna anyway. The flags are as before. Without a later anonymous mishna the dispute is not settled by that principle. -/
namespace Talmud.DisputeThenAnonymousRuling
open Catalog

def words : List String := ["אלא", "הלכה", "כר'", "יהודה", "למה", "לי", "מחלוקת", "ואחר", "כך", "סתם", "היא", "ומחלוקת", "ואח\"כ", "סתם", "הלכה", "כסתם"]

abbrev followsAnonymous (disputeFirst anonymousLater : Bool) : Bool := disputeFirst && anonymousLater

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 2).take 2 = ["כר'", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 7).take 4 = ["ואחר", "כך", "סתם", "היא"]) ∧
    (followsAnonymous true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 6 = ["אלא", "הלכה", "כר'", "יהודה", "למה", "לי"]) ∧
    (followsAnonymous d false = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.DisputeThenAnonymousRuling
