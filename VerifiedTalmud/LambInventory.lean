import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.LambInventory
open Catalog

/- SOURCE: Menachot 49b:10–12.
MODELING: Retain Ashi’s countercount to the proposed seven. Add one early and one late boundary item to a common interior count. The reply removes the early item. -/

def counted (p : Person) (core : Nat) (before : Bool) := if p=«rav-ashi» then core+1+(if before then 1 else 0) else core

def question (p : Person) (core : Nat) := if p = «ravina-(i)» then core+1 else core

theorem gap (n : Nat) : (question «ravina-(i)» 6 = 7 ∧ counted «rav-ashi» 6 true = 8) ∧
    (counted «rav-ashi» n true=counted «rav-ashi» n false+1) := by
  refine ⟨by decide, ?_⟩
  simp [counted]

theorem boundary (n : Nat) : counted «rav-ashi» n true=8 ∧ counted «rav-ashi» n false=7 ↔ n=6 := by
  simp [counted] <;> omega

end Talmud.LambInventory
