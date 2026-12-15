import VerifiedTalmud.Catalog
/-! 13a:5. The flags mark that the latter clause is Rabbi Yehuda’s and that one author holds both clauses. Then the first clause is Rabbi Yehuda’s too, not Rabbi’s. Number the groups 0 Israelites, 1 priests, 2 the anointed priest. On Rabbi Yehuda’s view (the latter clause) any two groups share the atonement. -/
namespace Talmud.RabbiOrRabbiYehudaOnAtonement
open Catalog

def words : List String := ["ומי", "מצית", "מוקמת", "לה", "כרבי", "והא", "מדסיפא", "רבי", "יהודה", "היא", "רישא", "נמי", "ר'", "יהודה", "היא", "דקתני", "סיפא", "אחד", "ישראל", "ואחד", "כהנים", "ואחד", "כהן", "משוח", "ומאן", "אית", "ליה", "האי", "סברא", "רבי", "יהודה", "מכלל", "דרישא", "ר'", "יהודה"]

abbrev yehudaThroughout (latterYehuda sameAuthor : Bool) : Bool := latterYehuda && sameAuthor
abbrev sameAtonement (yehudaView : Bool) (g1 g2 : Nat) : Bool := yehudaView || decide (g1 = g2)

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 4).take 1 = ["כרבי"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 7).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (l s : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 6).take 6 = ["מדסיפא", "רבי", "יהודה", "היא", "רישא", "נמי"]) ∧
    (yehudaThroughout l s = true ↔ l = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases s <;> decide

theorem consequence (a b : Nat) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 17).take 7 = ["אחד", "ישראל", "ואחד", "כהנים", "ואחד", "כהן", "משוח"]) ∧
    (sameAtonement true a b = true) := by
  refine ⟨by decide, ?_⟩
  simp [sameAtonement]

end Talmud.RabbiOrRabbiYehudaOnAtonement
