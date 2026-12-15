import VerifiedTalmud.Catalog
/-! 67b:13. Use common value units to model Mar Zutra’s comparison. Keep the proposed deduction fixed without choosing a statutory rate. The paragraph breaks before the continuation of the comparison. This is arithmetic under a fixed deduction, leaving the normative conclusion open. -/
namespace Talmud.MarZutrasAnalogyOfTheAncestralField
open Catalog

def words : List String := ["אמר", "מר", "זוטרא", "מאי", "טעמא", "דמאן", "דאכיל", "בנכייתא", "מידי", "דהוה", "אשדה", "אחוזה", "שדה", "אחוזה", "לאו", "אע\"ג", "דקא", "אכיל", "פירי", "טובא", "אמר", "רחמנא"]

abbrev excess76 (fruit deduction : Nat) := fruit - deduction

def inPassage (p : Person) : Bool :=
  if p = «mar-zutra» then decide ((words.drop 1).take 2 = ["מר", "זוטרא"]) else
  false

theorem textualCase (f d : Nat) :
    (inPassage «mar-zutra» = true ∧
     (words.drop 0).take 8 = ["אמר", "מר", "זוטרא", "מאי", "טעמא", "דמאן", "דאכיל", "בנכייתא"] ∧
     (words.drop 8).take 4 = ["מידי", "דהוה", "אשדה", "אחוזה"]) ∧
    (0 < excess76 f d ↔ d < f) := by
  refine ⟨by decide, ?_⟩
  unfold excess76
  omega

theorem consequence (d f n : Nat) :
    (inPassage «mar-zutra» = true ∧
     (words.drop 12).take 10 = ["שדה", "אחוזה", "לאו", "אע\"ג", "דקא", "אכיל", "פירי", "טובא", "אמר", "רחמנא"]) ∧
    (d ≤ f → excess76 (f+n) d = excess76 f d + n) := by
  refine ⟨by decide, ?_⟩
  unfold excess76
  omega

end Talmud.MarZutrasAnalogyOfTheAncestralField
