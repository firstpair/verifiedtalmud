import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 74b:5-9. Rav Pappa distinguishes a change in market price when interpreting Rabbi Shimon.
MODEL: Restrict to falling or unchanged prices without a favorable-price clause. Model availability of withdrawal, not its moral consequences.
-/
namespace Talmud.BuyerWithdrawal
open Catalog

def test (v : Person) (original current : Nat) := v=«rav-pappa» ∧ current<original

def attribution5 : List String := ["אמר", "ליה", "רבינא", "לרב", "פפא", "וממאי", "דרבנן", "היא", "דפליגי", "עליה", "דרבי", "שמעון", "דאמרי", "מעות", "לא", "קנו", "ואפילו", "הכי", "אי", "פסק", "כשער", "הגבוה", "שקיל", "כדהשתא", "אי", "לא", "פסק", "שקיל", "כדמעיקרא"]

def participant (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((attribution5.drop 2).take 1 = ["רבינא"]) else
  if p = «shimon-bar-yochai» then decide ((attribution5.drop 10).take 2 = ["דרבי", "שמעון"]) else
  false

theorem path (a b c : Nat) (h : c≤b) (k : b≤a) :
    (participant «ravina-(i)» = true ∧
     participant «shimon-bar-yochai» = true) ∧
    (test «rav-pappa» a c ↔ test «rav-pappa» a b ∨ test «rav-pappa» b c) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> omega

theorem reversal (a b : Nat) (h : test «rav-pappa» a b) :
    (participant «ravina-(i)» = true ∧
     participant «shimon-bar-yochai» = true) ∧
    (¬test «rav-pappa» a a ∧ b+(a-b)=a ∧ ¬test «rav-pappa» b a) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> omega

end Talmud.BuyerWithdrawal
