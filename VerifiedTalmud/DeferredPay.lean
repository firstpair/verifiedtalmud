import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Metzia 9:11:4. After promising tomorrow, the employer says payment was made. Resh Lakish and Yose ben Hanina differ on credibility.
MODEL: Track wage amounts left unresolved solely by this credibility dispute.
-/
namespace Talmud.DeferredPay
open Catalog

def openBalance (v : Person) (promised other : Nat) :=
  other + if v=«rabbi-shimon-b-lakish» then promised else 0

theorem gap (p o : Nat) :
    openBalance «rabbi-shimon-b-lakish» p o - openBalance «rabbi-yose-b-chanina» p o = p := by
  simp [openBalance,«rabbi-shimon-b-lakish»,«rabbi-yose-b-chanina»]

theorem sufficient (p o fund : Nat) :
    (openBalance «rabbi-yose-b-chanina» p o ≤ fund ∧ fund < openBalance «rabbi-shimon-b-lakish» p o) ↔
    o≤fund ∧ fund-o<p := by
  simp [openBalance,«rabbi-shimon-b-lakish»,«rabbi-yose-b-chanina»]; omega

end Talmud.DeferredPay
