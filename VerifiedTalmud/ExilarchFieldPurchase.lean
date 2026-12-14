import VerifiedTalmud.Catalog
/-! 102b:16. The flag records an explicit stipulation by the buyer who bought in the Exilarch’s name. This is Rav Sheshet’s explanation of the baraita. Only the stipulation is modeled. -/
namespace Talmud.ExilarchFieldPurchase
open Catalog

def words : List String := ["מאי", "קאמר", "אמר", "רב", "ששת", "ה\"ק", "הלוקח", "שדה", "מחבירו", "בשם", "ריש", "גלותא", "אין", "כופין", "אותו", "ריש", "גלותא", "למכור", "ואם", "אמר", "על", "מנת", "כופין", "את", "ריש", "גלותא", "למכור"]

abbrev compel (stipulated : Bool) := stipulated

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 4).take 1 = ["ששת"]) else
  false

theorem textualCase  :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 12).take 6 = ["אין", "כופין", "אותו", "ריש", "גלותא", "למכור"]) ∧
    (compel false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 18).take 9 = ["ואם", "אמר", "על", "מנת", "כופין", "את", "ריש", "גלותא", "למכור"]) ∧
    (compel s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ExilarchFieldPurchase
