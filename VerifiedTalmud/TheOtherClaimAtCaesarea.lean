import VerifiedTalmud.Catalog
/-! 65b:13–14. Restrict the hypothetical grounds for the award to the two in this discussion. Assume the proposed alternative claim is absent. The reply offers another sufficient ground for this award. It need not decide whether the obligation exists. -/
namespace Talmud.TheOtherClaimAtCaesarea
open Catalog

def paragraph13 : List String := ["מאי", "הוה", "עלה", "ת\"ש", "דאמר", "ר'", "אחא", "בר", "חנינא", "אמר", "ר'", "אבהו", "אמר", "ר'", "אסי", "עובדא", "הוה", "קמיה", "דרבי", "יוחנן", "בכנישתא", "דקיסרי", "ואמר", "יוציא", "ויתן", "כתובה", "ואי", "ס\"ד", "לא", "מפקדה", "כתובה", "מאי", "עבידתה"]
def paragraph14 : List String := ["דלמא", "בבאה", "מחמת", "טענה"]

def words : List String := paragraph13 ++ paragraph14
abbrev supportsPayment (obligation otherClaim : Bool) := obligation || otherClaim

def inPassage (p : Person) : Bool :=
  if p = «rabbi-aha-b-rabbi-hanina» then decide ((words.drop 5).take 4 = ["ר'", "אחא", "בר", "חנינא"]) else
  if p = «rabbi-abahu» then decide ((words.drop 10).take 2 = ["ר'", "אבהו"]) else
  if p = «rabbi-assi» then decide ((words.drop 13).take 2 = ["ר'", "אסי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 18).take 2 = ["דרבי", "יוחנן"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabbi-aha-b-rabbi-hanina» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 22).take 4 = ["ואמר", "יוציא", "ויתן", "כתובה"] ∧
     (words.drop 26).take 7 = ["ואי", "ס\"ד", "לא", "מפקדה", "כתובה", "מאי", "עבידתה"]) ∧
    (supportsPayment o false = true ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (o : Bool) :
    (inPassage «rabbi-aha-b-rabbi-hanina» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 33).take 4 = ["דלמא", "בבאה", "מחמת", "טענה"]) ∧
    (supportsPayment o true = true ∧ supportsPayment o true = supportsPayment (!o) true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.TheOtherClaimAtCaesarea
