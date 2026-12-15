import VerifiedTalmud.Catalog
/-! 76a:6–7. The first flag says the method of analogy holds, the second that the inference is refutable. Rava says that on either method the derivation does not work. The first flag is the method “infer from it and from it”, the second that the relative is forbidden. That method would carry stoning over to her daughter-in-law as well. -/
namespace Talmud.RavaOnBothMethodsOfAnalogy
open Catalog

def paragraph6 : List String := ["רבא", "אמר", "בין", "למ\"ד", "דון", "מינה", "ומינה", "בין", "למאן", "דאמר", "דון", "מינה", "ואוקי", "באתרה", "לא", "אתיא"]
def paragraph7 : List String := ["למאן", "דאמר", "דון", "מינה", "ומינה", "מה", "הוא", "כלתו", "אסורה", "אף", "היא", "נמי", "כלתה", "אסורה", "ומינה", "מה", "הוא", "בסקילה", "אף", "היא", "נמי", "בסקילה"]

def words : List String := paragraph6 ++ paragraph7
abbrev derivable (methodHolds refutable : Bool) : Bool := methodHolds && !refutable
abbrev stoned (fromAndFrom forbidden : Bool) : Bool := fromAndFrom && forbidden

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 1 = ["רבא"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 7).take 9 = ["בין", "למאן", "דאמר", "דון", "מינה", "ואוקי", "באתרה", "לא", "אתיא"]) ∧
    (derivable m true = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (f : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 30).take 8 = ["ומינה", "מה", "הוא", "בסקילה", "אף", "היא", "נמי", "בסקילה"]) ∧
    (stoned true f = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.RavaOnBothMethodsOfAnalogy
