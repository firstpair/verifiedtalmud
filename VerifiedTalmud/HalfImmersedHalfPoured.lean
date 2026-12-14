import VerifiedTalmud.Catalog
/-! 16a:7. The number counts kav of water poured over him. Nine kav suffice. The flags record whether he was purified wholly by immersion and wholly by pouring. Each alone is settled; the mixed case is the one left standing. -/
namespace Talmud.HalfImmersedHalfPoured
open Catalog

def words : List String := ["אמר", "רב", "פפא", "הרי", "אמרו", "בעל", "קרי", "חולה", "שנתנו", "עליו", "תשעה", "קבין", "מים", "טהור", "בעי", "רב", "פפא", "חציו", "בטבילה", "וחציו", "בנתינה", "מאי", "תיקו:"]

abbrev purified (kav : Nat) : Bool := decide (9 ≤ kav)
abbrev settled (allImmersion allPouring : Bool) := allImmersion || allPouring

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 0).take 3 = ["אמר", "רב", "פפא"]) else
  false

theorem textualCase (k : Nat) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 8).take 6 = ["שנתנו", "עליו", "תשעה", "קבין", "מים", "טהור"]) ∧
    (k ≥ 9 → purified k = true) := by
  refine ⟨by decide, ?_⟩
  intro h
  simp only [purified, decide_eq_true_eq]
  omega

theorem consequence (i p : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 17).take 6 = ["חציו", "בטבילה", "וחציו", "בנתינה", "מאי", "תיקו:"]) ∧
    (settled false false = false ∧ settled i true = true ∧ settled true p = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases p <;> decide

end Talmud.HalfImmersedHalfPoured
