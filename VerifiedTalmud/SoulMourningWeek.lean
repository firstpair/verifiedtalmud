import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 152a:15. Ḥisda speaks of mourning throughout seven days.
MODEL: Treat the starting day as day one and compare two proposed seven-day spans on discrete dates.
-/
namespace Talmud.SoulMourningWeek
open Catalog

def test (v : Person) (start day : Nat) := v=«rav-chisda» ∧ start≤day ∧ day<start+7

def attribution15 : List String := ["ואמר", "רבי", "יצחק", "קשה", "רימה", "למת", "כמחט", "בבשר", "החי", "שנאמר", "(איוב", "יד,", "כב)", "אך", "בשרו", "עליו", "יכאב", "אמר", "רב", "חסדא", "נפשו", "של", "אדם", "מתאבלת", "עליו", "כל", "שבעה", "שנא'", "ונפשו", "עליו", "תאבל", "וכתיב", "(בראשית", "נ,", "י)", "ויעש", "לאביו", "אבל", "שבעת", "ימים"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((attribution15.drop 1).take 2 = ["רבי", "יצחק"]) else
  if p = «book-of-job» then decide ((attribution15.drop 10).take 3 = ["(איוב", "יד,", "כב)"]) else
  false

theorem criterion (a b : Nat) (_h : a≤b) :
    (participant «rabbi-yitzhak» = true ∧
     participant «book-of-job» = true) ∧
    (test «rav-chisda» a b ↔ test «rav-chisda» b (a+6)) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (a d : Nat) :
    (participant «rabbi-yitzhak» = true ∧
     participant «book-of-job» = true) ∧
    (test «rav-chisda» a d ∧ test «rav-chisda» (a+6) d ↔ d=a+6) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.SoulMourningWeek
