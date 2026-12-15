import VerifiedTalmud.Catalog
/-! 19b:14. Take Rav Huna’s reported premises as the pair of flags for repetition and indispensability. Check the converse only on this example. It cannot establish a universal rule. The cited baraita continues beyond this fragment. -/
namespace Talmud.SaltAsAnObjectionToRepetition
open Catalog

def words : List String := ["מתקיף", "לה", "רב", "הונא", "הרי", "מלח", "דלא", "תנא", "ביה", "קרא", "ומעכבא", "ביה", "דתניא", "(במדבר", "יח,", "יט)", "ברית", "מלח", "עולם", "הוא", "שתהא"]

abbrev saltEvidence := (false,true)

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 2).take 2 = ["רב", "הונא"]) else
  false

theorem textualCase  :
    (inPassage «rav-huna» = true ∧
     (words.drop 0).take 12 = ["מתקיף", "לה", "רב", "הונא", "הרי", "מלח", "דלא", "תנא", "ביה", "קרא", "ומעכבא", "ביה"]) ∧
    (¬ (saltEvidence.2 = true → saltEvidence.1 = true)) := by
  refine ⟨by decide, ?_⟩
  simp

theorem consequence  :
    (inPassage «rav-huna» = true ∧
     (words.drop 6).take 6 = ["דלא", "תנא", "ביה", "קרא", "ומעכבא", "ביה"] ∧
     (words.drop 16).take 4 = ["ברית", "מלח", "עולם", "הוא"]) ∧
    (saltEvidence.1 = true → saltEvidence.2 = true) := by
  refine ⟨by decide, ?_⟩
  simp

end Talmud.SaltAsAnObjectionToRepetition
