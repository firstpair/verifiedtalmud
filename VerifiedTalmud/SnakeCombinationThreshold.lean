import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Keritot 4b:20-21. Ravina applies the combination principle to eating despite the absence of the parallel impurity inclusion.
MODEL: Take blood and flesh portions individually below a common threshold, separating their joint weight from separate liability.
-/
namespace Talmud.SnakeCombinationThreshold
open Catalog

def test (b f t : Nat) := b<t ∧ f<t ∧ t≤b+f

def attribution21 : List String := ["אמר", "רבינא", "הילכך", "דם", "נחש", "ובשרו", "מצטרפין", "מאי", "קמ\"ל", "היינו", "היקישא", "סד\"א", "שרץ", "דאיתרבי", "לטומאה", "איתרבי", "לאכילה", "נחש", "דלא", "איתרבי", "לטומאה", "לא", "איתרבי", "לאכילה", "קמ\"ל", "היקישא", "כל", "מילי", "דאין", "דמו", "חלוק", "מבשרו", "משמע"]

def participant (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((attribution21.drop 0).take 3 = ["אמר", "רבינא", "הילכך"]) else
  false

theorem criterion (b f t : Nat) (h : test b f t) :
    (participant «ravina-(i)» = true) ∧
    (0<b ∧ 0<f ∧ (t≤2*b ∨ t≤2*f)) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (b f t x : Nat) (h : test b f t) (k : x≤f) :
    (participant «ravina-(i)» = true) ∧
    (test (b+x) (f-x) t ↔ x<t-b) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.SnakeCombinationThreshold
