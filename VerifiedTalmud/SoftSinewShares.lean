import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sanhedrin 8:2:3. Rabbi Yohanan and Resh Lakish differ on counting soft sinews for subscription.
MODEL: Use fixed additive portions and a positive target. This abstracts the cited subscription comparison, not the unresolved extension to the opening case.
-/
namespace Talmud.SoftSinewShares
open Catalog

def test (v : Person) (m s t : Nat) := 0<t ∧ (v=«rabbi-yochanan-b-napacha» ∧ t≤m+s ∨ v=«rabbi-shimon-b-lakish» ∧ t≤m)

theorem criterion (m s t : Nat) :
    test «rabbi-yochanan-b-napacha» m s t ∧ ¬test «rabbi-shimon-b-lakish» m s t ↔ m<t ∧ t-m≤s := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

theorem boundary (m s t : Nat) (q : test «rabbi-yochanan-b-napacha» m s t) :
    test «rabbi-shimon-b-lakish» (m+s) 0 t ∧ (test «rabbi-shimon-b-lakish» m s t ↔ t≤m) := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

end Talmud.SoftSinewShares
