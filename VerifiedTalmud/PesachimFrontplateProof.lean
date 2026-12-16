import VerifiedTalmud.Catalog
import VerifiedTalmud.TwoRepliesConcerningTheFrontplate
/-! 16b:5–6. The answer offers rabbinic impurity as a witness against the proposed proof. The rejection takes his view to exclude both levels. With Torah impurity excluded, only the rabbinic premise can yield the impurity mentioned. -/
namespace Talmud.PesachimFrontplateProof
open Catalog

def paragraph5 : List String := ["ת\"ש", "על", "מה", "הציץ", "מרצה", "על", "הדם", "ועל", "הבשר", "ועל", "החלב", "שנטמא", "בין", "בשוגג", "בין", "במזיד", "בין", "באונס", "בין", "ברצון", "בין", "ביחיד", "בין", "בצבור"]
def paragraph6 : List String := ["מדרבנן", "ודלא", "(כיוסף)", "בן", "יועזר", "איש", "צרידה"]

def words : List String := paragraph5 ++ paragraph6
abbrev impure105 (torah rabbinic : Bool) := torah || rabbinic

def inPassage (p : Person) : Bool :=
  if p = «yose-b-yoezer» then decide ((words.drop 27).take 4 = ["בן", "יועזר", "איש", "צרידה"]) else
  false

abbrev parallelWords := (words.drop 0).take 23

theorem textualCase  :
    (inPassage «yose-b-yoezer» = true ∧
     (words.drop 5).take 7 = ["על", "הדם", "ועל", "הבשר", "ועל", "החלב", "שנטמא"] ∧
     (words.drop 24).take 1 = ["מדרבנן"] ∧
     parallelWords = ((Talmud.TwoRepliesConcerningTheFrontplate.paragraph8).drop 0).take 23) ∧
    (impure105 false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    (inPassage «yose-b-yoezer» = true ∧
     (words.drop 24).take 7 = ["מדרבנן", "ודלא", "(כיוסף)", "בן", "יועזר", "איש", "צרידה"]) ∧
    (impure105 false r = false ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.PesachimFrontplateProof
