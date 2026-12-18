import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 33b:1. Rava compares Havdala after prayer to Kiddush after prayer.
MODEL: In a pair of cases where prayer has already been recited, k and h denote performance over a cup. The positive precedent and analogy are independent premises. Test satisfaction of the two requirements.
-/
namespace Talmud.CupAfterPrayerParallel
open Catalog

def test (v : Person) (a k h : Prop) := v=«rava» ∧ (k ∧ (a → (h ↔ k)))

def attribution1 : List String := ["אמר", "ליה", "רבינא", "לרבא", "הלכתא", "מאי", "אמר", "ליה", "כי", "קידוש", "מה", "קידוש", "אף", "על", "גב", "דמקדש", "בצלותא", "מקדש", "אכסא", "אף", "הבדלה", "נמי", "אע\"ג", "דמבדיל", "בצלותא", "מבדיל", "אכסא:"]

def participant (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((attribution1.drop 2).take 1 = ["רבינא"]) else
  false

theorem criterion (k h : Prop) :
    (participant «ravina-(i)» = true) ∧
    (test «rava» False k h ∧ ¬test «rava» True k h ↔ k ∧ ¬h) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (a k : Prop) :
    (participant «ravina-(i)» = true) ∧
    ((test «rava» a k True ∧ test «rava» a k False) ↔ k ∧ ¬a) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.CupAfterPrayerParallel
