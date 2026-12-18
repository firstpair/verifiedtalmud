import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 124a:14-15. Resh Lakish and Rabbi Yohanan debate the significance of a scarf-sized remnant of hide.
MODEL: Use the alternative recension and fix the remnant at scarf size. Compare the route to purity by majority tearing, measured as torn length versus remainder.
-/
namespace Talmud.TornHideScarfRemainder
open Catalog

def test (v : Person) (h : Prop) (t r : Nat) := r<t ∧ (v=«rabbi-yochanan-b-napacha» ∨ v=«rabbi-shimon-b-lakish» ∧ ¬h)

def attribution14 : List String := ["ל\"א", "אמרי", "לה", "אמר", "רב", "הונא", "משום", "רבי", "ישמעאל", "ברבי", "יוסי", "ואפילו", "שייר", "בה", "כדי", "מעפורת"]

def participant (p : Person) : Bool :=
  if p = «rav-huna» then decide ((attribution14.drop 4).take 2 = ["רב", "הונא"]) else
  if p = «rabbi-yishmael-b-yose» then decide ((attribution14.drop 7).take 4 = ["רבי", "ישמעאל", "ברבי", "יוסי"]) else
  false

theorem criterion (h : Prop) (t r : Nat) :
    (participant «rav-huna» = true ∧
     participant «rabbi-yishmael-b-yose» = true) ∧
    (test «rabbi-yochanan-b-napacha» h t r ∧ ¬test «rabbi-shimon-b-lakish» h t r ↔ h ∧ r<t) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-shimon-b-lakish»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (t r k : Nat) (p : test «rabbi-yochanan-b-napacha» True t r) :
    (participant «rav-huna» = true ∧
     participant «rabbi-yishmael-b-yose» = true) ∧
    (test «rabbi-shimon-b-lakish» False t (r+k) ↔ k<t-r) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-shimon-b-lakish»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.TornHideScarfRemainder
