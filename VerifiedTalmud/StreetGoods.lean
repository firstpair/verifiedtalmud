import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 20a:9-13. Rav and Reish Lakish extend exemption to garments and vessels. Shmuel and Yoḥanan distinguish them from produce.
MODEL: Public-domain eating only. Input values in whole units, output half-units using the English qualification of half damages. Exclude any benefit payment.
-/
namespace Talmud.StreetGoods
open Catalog

def payment (v : Person) (total produce : Nat) :=
  if v=«shmuel-(amora)» ∨ v=«rabbi-yochanan-b-napacha» then total-produce else 0

theorem evidence (t p : Nat) (h : p≤t) :
    (payment «rav» t p ≠ payment «shmuel-(amora)» t p ↔ p<t) ∧ (payment «rabbi-shimon-b-lakish» t p ≠ payment «rabbi-yochanan-b-napacha» t p ↔ p<t) := by
  simp [payment,«rav»,«shmuel-(amora)»,«rabbi-shimon-b-lakish»,«rabbi-yochanan-b-napacha»]; omega

theorem recover (t p q : Nat) (h : p≤t) (k : q≤t) :
    payment «rabbi-yochanan-b-napacha» t p=payment «rabbi-yochanan-b-napacha» t q ↔ p=q := by
  simp [payment]; omega

end Talmud.StreetGoods
