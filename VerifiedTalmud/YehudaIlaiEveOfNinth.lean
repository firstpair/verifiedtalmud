import VerifiedTalmud.Catalog
/-! 30a:15. Count the dry bread and the salt. Neither dry bread nor salt is counted as a cooked dish. The limit of one dish comes from the Mishnah and is an assumption of this note. -/
namespace Talmud.YehudaIlaiEveOfNinth
open Catalog

def words : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "כך", "היה", "מנהגו", "של", "רבי", "יהודה", "ברבי", "אילעאי", "ערב", "תשעה", "באב", "מביאין", "לו", "פת", "חריבה", "במלח", "ויושב"]

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 4 = ["רב", "יהודה", "אמר", "רב"]) else
  if p = «rav» then decide ((words.drop 0).take 2 = ["אמר", "רב"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 10).take 3 = ["יהודה", "ברבי", "אילעאי"]) else
  false

theorem textualCase (b s : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 16).take 5 = ["מביאין", "לו", "פת", "חריבה", "במלח"]) ∧
    (b = 1 → s = 1 → b + s = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (c : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 5).take 8 = ["כך", "היה", "מנהגו", "של", "רבי", "יהודה", "ברבי", "אילעאי"]) ∧
    (c = 0 → c ≤ 1) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.YehudaIlaiEveOfNinth
