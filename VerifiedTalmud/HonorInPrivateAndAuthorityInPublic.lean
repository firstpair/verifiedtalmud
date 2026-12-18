import VerifiedTalmud.Catalog
/-! 103b:24. Read 103b:22–23 with the aligned explanation. Rabbi Yehuda HaNasi’s instruction to Rabban Gamliel applies in public. Jehoshaphat’s welcome illustrates honor in private. Warm denotes the outward display of affection. Test the proposed reconciliation in just these two settings. It prescribes different displays while leaving respect for the scholar intact. -/
namespace Talmud.HonorInPrivateAndAuthorityInPublic
open Catalog

def words : List String := ["לא", "קשיא", "הא", "בצינעא", "הא", "בפרהסיא"]

abbrev reconciles1667 (privateWarm publicWarm : Bool) := privateWarm && !publicWarm
def inPassage (p : Person) : Bool := [«rabi»,«rabban-gamliel-b-rabbi-(iii)»,«yehoshafat»].contains p

theorem textualCase (a b : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabban-gamliel-b-rabbi-(iii)» = true ∧
     inPassage «yehoshafat» = true ∧
     (words.drop 0).take 6 = ["לא", "קשיא", "הא", "בצינעא", "הא", "בפרהסיא"]) ∧
    (reconciles1667 a b = true ↔ a = true ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabban-gamliel-b-rabbi-(iii)» = true ∧
     inPassage «yehoshafat» = true ∧
     (words.drop 2).take 4 = ["הא", "בצינעא", "הא", "בפרהסיא"]) ∧
    (reconciles1667 a a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.HonorInPrivateAndAuthorityInPublic
