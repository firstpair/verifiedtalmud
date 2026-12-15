import VerifiedTalmud.Catalog
/-! 56b:2. The flags mark that the offering is an additional (musaf) offering and that the outgoing watch performed it. Rav Yehuda rules that the hides of the additional offerings are divided between both watches. The baraita assigns the outgoing watch the morning offering and the additional offerings, but it deals with who performs the rite, not with dividing; so the division of hides stands. -/
namespace Talmud.RavYehudaOnDividingTheAdditionalOfferings
open Catalog

def words : List String := ["אמר", "רב", "יהודה", "ובמוספין", "חולקין", "מיתיבי", "משמרה", "היוצאת", "עושה", "תמיד", "של", "שחר", "ומוספין", "משמרה", "הנכנסת", "עושה", "תמיד", "של", "בין", "הערבים", "ובזיכין", "ואילו", "מוספין", "חולקין", "לא", "קתני", "האי", "תנא", "בחלוקה", "לא", "קא", "מיירי"]

abbrev incomingShares (additional outgoingPerformed : Bool) : Bool := additional || !outgoingPerformed

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 2).take 1 = ["יהודה"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 0).take 5 = ["אמר", "רב", "יהודה", "ובמוספין", "חולקין"]) ∧
    (incomingShares true o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (w : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 26).take 6 = ["האי", "תנא", "בחלוקה", "לא", "קא", "מיירי"]) ∧
    (incomingShares true true = true ∧ incomingShares false true = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.RavYehudaOnDividingTheAdditionalOfferings
