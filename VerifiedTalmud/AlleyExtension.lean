import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 10a:7. Rami bar Abba in Rav Huna's name on a side post flush inside and visible outside. See 10a:8 for the deductions.
MODEL: Whole cubits of positive projection and distance along the alley. Open interval up to the inner edge.
-/
namespace Talmud.AlleyExtension
open Catalog

def usable (v : Person) (length projection x : Nat) :=
  v = «rami-b-abba» ∧ 0 < projection ∧ projection < 4 ∧ x < length

def attribution7 : List String := ["א\"ל", "אביי", "את", "אמרת", "ניהלן", "ואהא", "אמרת", "ניהלן", "דאמר", "רמי", "בר", "אבא", "אמר", "רב", "הונא", "לחי", "המושך", "עם", "דפנו", "של", "מבוי", "פחות", "מד'", "אמות", "נידון", "משום", "לחי", "ומשתמש", "עם", "חודו", "הפנימי", "ד'", "אמות", "נידון", "משום", "מבוי", "ואסור", "להשתמש", "בכולו"]

def participant (p : Person) : Bool :=
  if p = «abaye» then decide ((attribution7.drop 0).take 3 = ["א\"ל", "אביי", "את"]) else
  if p = «rav-huna» then decide ((attribution7.drop 12).take 4 = ["אמר", "רב", "הונא", "לחי"]) else
  false

theorem frontier (l p x : Nat) (h : usable «rami-b-abba» l p x) :
    (participant «abaye» = true ∧
     participant «rav-huna» = true) ∧
    (¬ usable «rami-b-abba» l (p+1) x ↔ p = 3) := by
  refine ⟨by decide, ?_⟩
  simp [usable] at *
  omega

theorem interior (l p x : Nat) (h : usable «rami-b-abba» l p x) :
    x < l ∧ ∀ y, l ≤ y → y < l + p → ¬ usable «rami-b-abba» l p y := by
  simp [usable] at *
  grind

end Talmud.AlleyExtension
