import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 98b:5. Amemar contrasts full enforceable value with bare paper compensation under the two approaches to indirect damage.
MODEL: Take both valuations in the same units with debt value at least paper value.
-/
namespace Talmud.DocumentDamages
open Catalog

def test (v : Person) (indirect : Bool) (claim paper : Nat) := if v=«amemar» ∧ indirect then claim else paper

def attribution5 : List String := ["אמר", "אמימר", "מאן", "דדאין", "דינא", "דגרמי", "מגבי", "ביה", "דמי", "שטרא", "מעליא", "ומאן", "דלא", "דאין", "דינא", "דגרמי", "מגבי", "ביה", "דמי", "ניירא", "בעלמא", "הוה", "עובדא", "וכפייה", "רפרם", "לרב", "אשי", "ואגבי", "ביה", "כי", "כשורא", "לצלמא:"]

def participant (p : Person) : Bool :=
  if p = «rafram-unspecified» then decide ((attribution5.drop 24).take 1 = ["רפרם"]) else
  if p = «rav-ashi» then decide ((attribution5.drop 25).take 2 = ["לרב", "אשי"]) else
  false

theorem difference (c p x : Nat) (h : p≤c) :
    (participant «rafram-unspecified» = true ∧
     participant «rav-ashi» = true) ∧
    (test «amemar» true c p-test «amemar» false c p=x ↔ c=p+x) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> omega

theorem pool (a b c d : Nat) (h : b≤a) (k : d≤c) :
    (participant «rafram-unspecified» = true ∧
     participant «rav-ashi» = true) ∧
    (test «amemar» true (a+c) (b+d)=test «amemar» false (a+c) (b+d) ↔ a=b ∧ c=d) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> omega

end Talmud.DocumentDamages
