import VerifiedTalmud.Catalog
import VerifiedTalmud.BoneRemotePortion
/-! 84b:21. The reply marker joins Rabbi Yohanan’s objection at 84b:20 to Reish Lakish’s answer at 85a:1. Count an olive-sized quantity of marrow at the break as a local quantity. Count the local quantity first. Contrast the broader test in the objection with the reply requiring a quantity at the break. Ignore aggregation of smaller amounts. -/
namespace Talmud.TheReplyAcrossThePageOnMarrow
open Catalog

def words : List String := ["א\"ל"]

abbrev enough1700 := Talmud.BoneRemotePortion.enough
abbrev local1700 (outside inside : Bool) := outside || inside
def inPassage (p : Person) : Bool := [«rabbi-shimon-b-lakish»,«rabbi-yochanan-b-napacha»].contains p

theorem textualCase (m : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 1 = ["א\"ל"]) ∧
    (local1700 false m = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (e m r : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 1 = ["א\"ל"]) ∧
    (enough1700 (local1700 e m) r ≠ local1700 e m ↔ e = false ∧ m = false ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases m <;> cases r <;> decide

end Talmud.TheReplyAcrossThePageOnMarrow
