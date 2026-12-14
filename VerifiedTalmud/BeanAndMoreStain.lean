import VerifiedTalmud.Catalog
/-! 14b:1. Measure the mark and the bean in one unit of area with whole values. “A bean and more” is read as strictly larger than a bean. The reply treats the conceded size requirement as the mark of a stain. Smaller marks fail the test. -/
namespace Talmud.BeanAndMoreStain
open Catalog

def words : List String := ["אמר", "לו", "ר'", "חייא", "אי", "אתה", "מודה", "שצריכה", "כגריס", "ועוד", "א\"ל", "אבל", "אמר", "לו", "א\"כ", "(אתה)", "אף", "אתה", "עשיתו", "כתם"]

def stain (size bean : Nat) := bean < size

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((words.drop 3).take 1 = ["חייא"]) else
  false

theorem textualCase (s g : Nat) :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 4).take 6 = ["אי", "אתה", "מודה", "שצריכה", "כגריס", "ועוד"]) ∧
    (stain s g ↔ g + 1 ≤ s) := by
  refine ⟨by decide, ?_⟩
  unfold stain
  omega

theorem consequence (s g : Nat) :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 16).take 4 = ["אף", "אתה", "עשיתו", "כתם"]) ∧
    (s ≤ g → ¬ stain s g) := by
  refine ⟨by decide, ?_⟩
  unfold stain
  omega

end Talmud.BeanAndMoreStain
