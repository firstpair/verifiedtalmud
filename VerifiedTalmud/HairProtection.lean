import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 120a:2-3. Rabbi Yoḥanan includes hair as protection, while Reish Lakish rejects this extension.
MODEL: Assume all other qualifying parts already counted, using common volume ticks. Test only contribution to the measure.
-/
namespace Talmud.HairProtection
open Catalog

def test (v : Person) (base hair needed : Nat) := needed≤base+(if v=«rabbi-yochanan-b-napacha» then hair else 0)

theorem threshold (b h n : Nat) :
    (test «rabbi-yochanan-b-napacha» b h n ∧ ¬test «rabbi-shimon-b-lakish» b h n) ↔ 0<n-b ∧ n-b≤h := by
  simp [test,«rabbi-shimon-b-lakish»,«rabbi-yochanan-b-napacha»] at * <;> omega

theorem split (b h n k : Nat) (h' : k≤h) :
    (test «rabbi-yochanan-b-napacha» (b+k) (h-k) n ↔ test «rabbi-yochanan-b-napacha» b h n) ∧ (test «rabbi-shimon-b-lakish» (b+k) (h-k) n ↔ n-b≤k) := by
  simp [test,«rabbi-shimon-b-lakish»,«rabbi-yochanan-b-napacha»] at * <;> omega

end Talmud.HairProtection
