import VerifiedTalmud.Catalog
/-! 74b:16. Rabbi Ammi and Rabbi Asi each give one reading; the text leaves unsaid which said which, so only their number is modeled. One reading each, both on the same verse. -/
namespace Talmud.WineRedInTheCup
open Catalog

def words : List String := ["(משלי", "כג,", "לא)", "כי", "יתן", "בכוס", "עינו", "יתהלך", "במישרים", "ר'", "אמי", "ור'", "אסי", "חד", "אמר", "כל", "הנותן"]

abbrev bothNamed : Nat := 2
abbrev opinions : Nat := 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 9).take 3 = ["ר'", "אמי", "ור'"]) else
  if p = «rabbi-assi» then decide ((words.drop 11).take 3 = ["ור'", "אסי", "חד"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 9).take 6 = ["ר'", "אמי", "ור'", "אסי", "חד", "אמר"]) ∧
    (n = bothNamed → n = 2) := by
  refine ⟨by decide, ?_⟩
  unfold bothNamed
  omega

theorem consequence  :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 3).take 6 = ["כי", "יתן", "בכוס", "עינו", "יתהלך", "במישרים"]) ∧
    (opinions / bothNamed = 1 ∧ opinions = bothNamed) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WineRedInTheCup
