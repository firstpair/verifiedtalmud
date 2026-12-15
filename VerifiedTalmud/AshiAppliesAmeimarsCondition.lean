import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 103a:10. Rav Ashi applies the condition to bar Uva. The exclusion concerns ability to perform ḥalitza in the circumstances described. Bar Kipof joins bar Uva. The list distinguishes the two men while assigning the same result. -/
namespace Talmud.AshiAppliesAmeimarsCondition
open Catalog

def words : List String := ["אמר", "רב", "אשי", "למאי", "דקאמר", "אמימר", "לאו", "בר", "אובא", "חליץ", "ולאו", "בר", "קיפוף", "חליץ:"]

abbrev excluded : List Person := [«bar-uva»,«bar-kipof»]

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 1).take 2 = ["רב", "אשי"]) else
  if p = «amemar» then decide ((words.drop 5).take 1 = ["אמימר"]) else
  if p = «bar-uva» then decide ((words.drop 7).take 2 = ["בר", "אובא"]) else
  if p = «bar-kipof» then decide ((words.drop 11).take 2 = ["בר", "קיפוף"]) else
  false

theorem textualCase  :
    (inPassage «rav-ashi» = true ∧
     inPassage «amemar» = true ∧
     inPassage «bar-uva» = true ∧
     inPassage «bar-kipof» = true ∧
     (words.drop 0).take 6 = ["אמר", "רב", "אשי", "למאי", "דקאמר", "אמימר"] ∧
     (words.drop 6).take 4 = ["לאו", "בר", "אובא", "חליץ"]) ∧
    (excluded.head? = some «bar-uva») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-ashi» = true ∧
     inPassage «amemar» = true ∧
     inPassage «bar-uva» = true ∧
     inPassage «bar-kipof» = true ∧
     (words.drop 10).take 4 = ["ולאו", "בר", "קיפוף", "חליץ:"]) ∧
    («bar-kipof» ∈ excluded ∧ excluded.Nodup ∧ excluded.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AshiAppliesAmeimarsCondition
