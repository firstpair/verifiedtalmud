import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Megillah 19a:20. Rav’s three sinew stitches are qualified by Rav Nahman’s three-part distribution.
MODEL: At the exact minimum of three model each region by its nonnegative count, excluding linen.
-/
namespace Talmud.ThreeStitchDistribution
open Catalog

def test (v : Person) (a b c : Nat) := a+b+c=3 ∧ (v=«rav» ∨ v=«rav-nachman-b-yaakov» ∧ 0<a ∧ 0<b ∧ 0<c)

def attribution20 : List String := ["וא\"ר", "חלבו", "אמר", "רב", "חמא", "בר", "גוריא", "אמר", "רב", "מגילה", "נקראת", "ספר", "ונקראת", "אגרת", "נקראת", "ספר", "שאם", "תפרה", "בחוטי", "פשתן", "פסולה", "ונקראת", "אגרת", "שאם", "הטיל", "בה", "שלשה", "חוטי", "גידין", "כשרה", "אמר", "רב", "נחמן", "ובלבד", "שיהו", "משולשין"]

def participant (p : Person) : Bool :=
  if p = «rabbi-helbo» then decide ((attribution20.drop 1).take 1 = ["חלבו"]) else
  if p = «rav-hama-b-gurya» then decide ((attribution20.drop 3).take 4 = ["רב", "חמא", "בר", "גוריא"]) else
  if p = «rav» then decide ((attribution20.drop 7).take 3 = ["אמר", "רב", "מגילה"]) else
  false

theorem criterion (a b c : Nat) :
    (participant «rabbi-helbo» = true ∧
     participant «rav-hama-b-gurya» = true ∧
     participant «rav» = true) ∧
    (test «rav-nachman-b-yaakov» a b c ↔ a=1 ∧ b=1 ∧ c=1) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav»,«rav-nachman-b-yaakov»] at * <;> grind

theorem boundary (a b c : Nat) (h : test «rav» a b c) :
    (participant «rabbi-helbo» = true ∧
     participant «rav-hama-b-gurya» = true ∧
     participant «rav» = true) ∧
    (¬test «rav-nachman-b-yaakov» a b c ↔ 2≤a ∨ 2≤b ∨ 2≤c) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav»,«rav-nachman-b-yaakov»] at * <;> grind

end Talmud.ThreeStitchDistribution
