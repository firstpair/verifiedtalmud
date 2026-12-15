import VerifiedTalmud.Catalog
/-! 5a:8–9. Yishmael’s school treats the two forms as semantically equivalent. The answer permits that route in the absence of a matching form. An exact match determines the choice regardless of whether a synonymous alternative also exists. -/
namespace Talmud.ExactWordsBeforeEquivalentWords
open Catalog

def paragraph8 : List String := ["ומאי", "נפקא", "מינה", "והא", "תנא", "דבי", "ר'", "ישמעאל", "(ויקרא", "יד,", "לט)", "ושב", "הכהן", "ובא", "הכהן", "זו", "היא", "שיבה", "זו", "היא", "ביאה"]
def paragraph9 : List String := ["הני", "מילי", "היכא", "דליכא", "דדמי", "ליה", "אבל", "היכא", "דאיכא", "דדמי", "ליה", "מדדמי", "ליה", "ילפינן"]

def words : List String := paragraph8 ++ paragraph9
inductive Link where | identical | equivalent deriving DecidableEq
abbrev prefer (exactAvailable equivalentAvailable : Bool) := if exactAvailable then some Link.identical else if equivalentAvailable then some Link.equivalent else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 6).take 2 = ["ר'", "ישמעאל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 11).take 10 = ["ושב", "הכהן", "ובא", "הכהן", "זו", "היא", "שיבה", "זו", "היא", "ביאה"] ∧
     (words.drop 23).take 4 = ["היכא", "דליכא", "דדמי", "ליה"]) ∧
    (prefer false true = some .equivalent ∧ prefer false false = none) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 27).take 8 = ["אבל", "היכא", "דאיכא", "דדמי", "ליה", "מדדמי", "ליה", "ילפינן"]) ∧
    (prefer true e = some .identical) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.ExactWordsBeforeEquivalentWords
