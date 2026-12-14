import VerifiedTalmud.Catalog
/-! 49b:5. The first flag marks a craftsman’s hides; the second selects Rabbi Yosei’s opinion. He permits both kinds. -/
namespace Talmud.HidesOfHouseholderAndCraftsman
open Catalog

def words : List String := ["כתנאי", "עורות", "של", "בעה\"ב", "מטלטלין", "אותן", "ושל", "אומן", "אין", "מטלטלין", "אותן", "ר'", "יוסי", "אומר", "אחד", "זה", "ואחד", "זה", "מטלטלין", "אותן:"]

abbrev movable (craftsman yose : Bool) := yose || !craftsman

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 12).take 1 = ["יוסי"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 6).take 5 = ["ושל", "אומן", "אין", "מטלטלין", "אותן"]) ∧
    (movable c false = true ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 14).take 6 = ["אחד", "זה", "ואחד", "זה", "מטלטלין", "אותן:"]) ∧
    (movable c true = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.HidesOfHouseholderAndCraftsman
