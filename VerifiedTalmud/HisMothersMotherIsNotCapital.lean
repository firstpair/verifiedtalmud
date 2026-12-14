import VerifiedTalmud.Catalog
/-! 75b:9–10. The first flag marks that the woman’s mother’s mother is forbidden, the second that the comparison holds. If it held, the man’s mother’s mother would be forbidden to him as well. Generations are counted upward from the man: one is his mother, two her mother. “She is your mother” makes him liable for his mother and not for his mother’s mother. -/
namespace Talmud.HisMothersMotherIsNotCapital
open Catalog

def paragraph9 : List String := ["אי", "מה", "היא", "אם", "אמה", "אסורה", "אף", "הוא", "אם", "אמו", "אסורה"]
def paragraph10 : List String := ["אמר", "אביי", "אמר", "קרא", "אמך", "היא", "משום", "אמו", "אתה", "מחייבו", "ואי", "אתה", "מחייבו", "משום", "אם", "אמו"]

def words : List String := paragraph9 ++ paragraph10
abbrev analogyForbids (herMothersMotherForbidden analogyHolds : Bool) := herMothersMotherForbidden && analogyHolds
abbrev capitalFor (generation : Nat) : Bool := generation == 1

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 11).take 4 = ["אמר", "אביי", "אמר", "קרא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 6).take 5 = ["אף", "הוא", "אם", "אמו", "אסורה"]) ∧
    (analogyForbids true true = true ∧ analogyForbids true false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     (words.drop 17).take 4 = ["משום", "אמו", "אתה", "מחייבו"]) ∧
    (capitalFor 1 = true ∧ capitalFor 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HisMothersMotherIsNotCapital
