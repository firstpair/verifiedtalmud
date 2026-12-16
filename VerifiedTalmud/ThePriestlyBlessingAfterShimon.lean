import VerifiedTalmud.Catalog
/-! 39b:4. The previous paragraph reports Shimon HaTzaddik’s death. His fellow priests refrained specifically from blessing with the explicit Name. For an actual blessing the restriction rules out that form. With the explicit Name absent, both silence and a blessing in another form satisfy this limited report. -/
namespace Talmud.ThePriestlyBlessingAfterShimon
open Catalog

def words : List String := ["ונמנעו", "אחיו", "הכהנים", "מלברך", "בשם"]

abbrev refrain964 (bless explicitName : Bool) := !(bless && explicitName)

def inPassage (p : Person) : Bool :=
  if p = «shimon-hatzaddik» then decide ((words.drop 1).take 2 = ["אחיו", "הכהנים"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «shimon-hatzaddik» = true ∧
     (words.drop 0).take 5 = ["ונמנעו", "אחיו", "הכהנים", "מלברך", "בשם"]) ∧
    (refrain964 true e = true ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence  :
    (inPassage «shimon-hatzaddik» = true ∧
     (words.drop 3).take 2 = ["מלברך", "בשם"]) ∧
    (refrain964 false false = true ∧ refrain964 true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThePriestlyBlessingAfterShimon
