import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 73a:4-5. Rabbi Yoḥanan counts 39 labors. Reish Lakish requires ignorance of both prohibition and karet, prompting recourse to the boundary law.
MODEL: Counts among the 39 where karet is unknown throughout. Assume Sabbath recognition through a known prohibition or the independent boundary rule only.
-/
namespace Talmud.WorkAwareness
open Catalog

def allCases (v : Person) (known : Nat) (limit : Prop) :=
  known≤39 ∧ (known>0 ∨ limit) ∧ (v=«rabbi-yochanan-b-napacha» ∨ known=0)

theorem outside (k : Nat) (p : Prop) :
    allCases «rabbi-shimon-b-lakish» k p ↔ k=0 ∧ p := by
  simp [allCases,«rabbi-shimon-b-lakish»,«rabbi-yochanan-b-napacha»]; grind

theorem difference (k : Nat) (p : Prop) :
    (allCases «rabbi-yochanan-b-napacha» k p ∧ ¬allCases «rabbi-shimon-b-lakish» k p) ↔ 0<k ∧ k≤39 := by
  simp [allCases,«rabbi-shimon-b-lakish»,«rabbi-yochanan-b-napacha»]; grind

end Talmud.WorkAwareness
