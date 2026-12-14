import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Challah  3:5:8. Immi's report, Hiyya bar Abba's reversal, and Yose's
reconstruction from the previous discussion of a tevul yom.
MODEL: p records that contact between the loaves counts biblically.
No correspondence between ritual cases is silently assumed.
-/
namespace Talmud.DoughAttribution
open Catalog

def report (speaker : Person) (p : Person → Prop) :=
  (speaker = «rabbi-ammi» ∧ p «rabbi-yochanan-b-napacha» ∧ ¬p «rabbi-shimon-b-lakish») ∨
  (speaker = «rabbi-chiyya-b-abba» ∧ ¬p «rabbi-yochanan-b-napacha» ∧ p «rabbi-shimon-b-lakish»)

theorem alternatives (p : Person → Prop) :
    (report «rabbi-ammi» p ∨ report «rabbi-chiyya-b-abba» p) ↔
      ¬(p «rabbi-yochanan-b-napacha» ↔ p «rabbi-shimon-b-lakish») := by
  simp [report,«rabbi-ammi»,«rabbi-chiyya-b-abba»]
  grind

theorem reconstruction (p : Person → Prop)
    (h : report «rabbi-ammi» p ∨ report «rabbi-chiyya-b-abba» p)
    (bridge : ¬ p «rabbi-shimon-b-lakish») :
    report «rabbi-ammi» p ∧ ¬report «rabbi-chiyya-b-abba» p := by
  simp [report,«rabbi-ammi»,«rabbi-chiyya-b-abba»,bridge] at *
  exact h

theorem exceptionAlone :
    ¬∃ classify : Prop → Prop, ∀ p, (report «rabbi-ammi» p ∨
      report «rabbi-chiyya-b-abba» p) →
      (classify (¬(p «rabbi-yochanan-b-napacha» ↔ p «rabbi-shimon-b-lakish»)) ↔
       report «rabbi-ammi» p) := by
  rintro ⟨f,h⟩
  have first := h (· = «rabbi-yochanan-b-napacha»)
  have second := h (· = «rabbi-shimon-b-lakish»)
  simp [report, «rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»,
    «rabbi-ammi»,«rabbi-chiyya-b-abba»] at first second
  exact second first

end Talmud.DoughAttribution
