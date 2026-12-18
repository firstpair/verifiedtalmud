import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.CatalogAdditions

/-!
SOURCE: Avodah Zarah 72a:7-8. Rav Ḥisda takes the case to Rav Huna. The cited rule combines unloading and fixing the price before measurement.
MODEL: Model when neither party may retract after entry into the buyer’s house. Treat the two times as distinct in applications.
-/
namespace Talmud.UnloadingAndPrice
open Catalog

def test (v : Person) (questioner : Person) (unloaded : Prop) (price measure : Nat) := v=«rav-huna» ∧ questioner=«rav-chisda» ∧ unloaded ∧ price<measure

def attribution7 : List String := ["ת\"ש", "דאמר", "רב", "אידי", "בר", "אבין", "עובדא", "הוה", "בי", "רב", "חסדא", "ורב", "חסדא", "בי", "רב", "הונא", "ופשטיה", "מהא", "דתנן", "משך", "חמריו", "ופועליו", "והכניסן", "לתוך", "ביתו", "בין", "פסק", "עד", "שלא", "מדד", "ובין", "מדד", "עד", "שלא", "פסק", "לא", "קנה", "ושניהן", "יכולין", "לחזור", "בהן"]

def participant (p : Person) : Bool :=
  if p = «rav-idi-bar-avin-unspecified» then decide ((attribution7.drop 2).take 4 = ["רב", "אידי", "בר", "אבין"]) else
  false

theorem criterion (u p : Prop) (a m : Nat) :
    (participant «rav-idi-bar-avin-unspecified» = true) ∧
    (test «rav-huna» «rav-chisda» u a m ∧ ¬test «rav-huna» «rav-chisda» p a m ↔ u ∧ ¬p ∧ a<m) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav-huna»,«rav-chisda»] at * <;> grind

theorem boundary (a m k : Nat) (u : Prop) (h : test «rav-huna» «rav-chisda» u a m) :
    (participant «rav-idi-bar-avin-unspecified» = true) ∧
    (test «rav-huna» «rav-chisda» u (a+k) m ↔ k<m-a) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav-huna»,«rav-chisda»] at * <;> grind

end Talmud.UnloadingAndPrice
