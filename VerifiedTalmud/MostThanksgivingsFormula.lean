import VerifiedTalmud.Catalog
/-! 59b:8. Let m count the thanksgivings covered by “most” and a count all of them, with m strictly smaller as the objection assumes. Count the original wording and Rava’s proposed wording once each. -/
namespace Talmud.MostThanksgivingsFormula
open Catalog

def words : List String := ["רוב", "ההודאות", "ולא", "כל", "ההודאות", "אמר", "רבא", "אימא", "האל", "ההודאות", "א\"ר", "פפא", "הלכך", "נימרינהו", "לתרוייהו", "רוב", "ההודאות", "והאל", "ההודאות"]

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 6).take 1 = ["רבא"]) else
  if p = «rav-pappa» then decide ((words.drop 11).take 1 = ["פפא"]) else
  false

theorem textualCase (m a : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 0).take 5 = ["רוב", "ההודאות", "ולא", "כל", "ההודאות"]) ∧
    (m < a → m ≠ a) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (x y : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 13).take 6 = ["נימרינהו", "לתרוייהו", "רוב", "ההודאות", "והאל", "ההודאות"]) ∧
    (x = 1 → y = 1 → x + y = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.MostThanksgivingsFormula
