import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 107a:12-13. Rav Ḥisda explains the distinction between the voluntary declaration and automatic bond by consent. The next line challenges its reach.
MODEL: Test the proposed explanation on those two components only, preserving the objection.
-/
namespace Talmud.RefusalGround
open Catalog

def test (v : Person) (consensual removable : Prop) := v=«rav-chisda» ∧ (consensual ↔ removable)

def attribution12 : List String := ["ב\"ש", "אומרים", "בבעל", "וכו':", "אמר", "רבי", "אושעיא", "ממאנת", "למאמרו", "ואינה", "ממאנת", "לזיקתו", "אמר", "רב", "חסדא", "מאי", "טעמא", "דרבי", "אושעיא", "מאמר", "דמדעתה", "מציא", "עקרא", "זיקה", "דבעל", "כרחה", "לא", "מציא", "עקרא"]

def participant (p : Person) : Bool :=
  if p = «rabbi-oshaya» then decide ((attribution12.drop 5).take 2 = ["רבי", "אושעיא"]) else
  false

theorem distinguish (a b c d : Prop) (h : test «rav-chisda» a b) (k : test «rav-chisda» c d) :
    (participant «rabbi-oshaya» = true) ∧
    ((a ↔ c) ↔ (b ↔ d)) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem counter (c r : Prop) :
    (participant «rabbi-oshaya» = true) ∧
    ((¬test «rav-chisda» c r ∧ ¬c) ↔ ¬c ∧ r) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.RefusalGround
