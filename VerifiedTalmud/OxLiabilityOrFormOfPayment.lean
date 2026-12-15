import VerifiedTalmud.Catalog
/-! 44b:7–8. He matches payments. Ransom is a payment by the owner, while the death of the ox concerns the ox and is no payment. The first flag selects the payment criterion. He matches the bearer of liability. The death of the ox and the injury concern the ox, whereas ransom concerns the owner. -/
namespace Talmud.OxLiabilityOrFormOfPayment
open Catalog

def paragraph7 : List String := ["ור'", "יהודה", "נמי", "נילף", "מקטליה", "דנין", "תשלומין", "מתשלומין", "ואין", "דנין", "תשלומין", "ממיתה"]
def paragraph8 : List String := ["ור'", "שמעון", "נמי", "נילף", "מכופרו", "דנין", "חיוביה", "דשור", "מחיוביה", "דשור", "לאפוקי", "כופר", "דחיוביה", "דבעלים", "הוא"]

def words : List String := paragraph7 ++ paragraph8
abbrev acceptsSource (byPayment isPayment oxLiability : Bool) := if byPayment then isPayment else oxLiability

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 0).take 2 = ["ור'", "יהודה"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 12).take 2 = ["ור'", "שמעון"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 5).take 7 = ["דנין", "תשלומין", "מתשלומין", "ואין", "דנין", "תשלומין", "ממיתה"]) ∧
    (acceptsSource true true false = true ∧ acceptsSource true false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 17).take 5 = ["דנין", "חיוביה", "דשור", "מחיוביה", "דשור"]) ∧
    (acceptsSource false true false = false ∧ acceptsSource false false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OxLiabilityOrFormOfPayment
