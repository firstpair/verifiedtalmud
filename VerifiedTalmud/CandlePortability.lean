import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 45b:10-11. Reish Lakish distinguishes one-handed candelabra. Rabbi Yoḥanan disallows both sizes here.
MODEL: Use just the reported rulings before the later explanation. Exclude ordinary lamps.
-/
namespace Talmud.CandlePortability
open Catalog

def test (v : Person) (light heavy : Nat) := if v=«rabbi-shimon-b-lakish» then heavy else light+heavy

theorem separate (l h : Nat) :
    test «rabbi-shimon-b-lakish» l h < test «rabbi-yochanan-b-napacha» l h ↔ 0<l := by
  simp [test,«rabbi-shimon-b-lakish»,«rabbi-yochanan-b-napacha»] at * <;> omega

theorem replacement (l h k : Nat) (p : k≤l) :
    test «rabbi-yochanan-b-napacha» (l-k) (h+k)=test «rabbi-yochanan-b-napacha» l h ∧ test «rabbi-shimon-b-lakish» (l-k) (h+k)=test «rabbi-shimon-b-lakish» l h+k := by
  simp [test,«rabbi-shimon-b-lakish»,«rabbi-yochanan-b-napacha»] at * <;> omega

end Talmud.CandlePortability
