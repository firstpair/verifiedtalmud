import VerifiedTalmud.Catalog
/-! 79b:19–20. By the first tanna they offer it in impurity, since a communal offering is not divided; the inputs are the impure and pure counts. A single individual does not tip the community into impurity: a margin of one is not enough. -/
namespace Talmud.MajorityOfOneInImpurity
open Catalog

def paragraph19 : List String := ["גופא", "הרי", "שהיו", "ישראל", "מחצה", "טהורין", "ומחצה", "טמאין", "הללו", "עושין", "לעצמן", "והללו", "עושין", "לעצמן", "היו", "טמאין", "עודפין", "על", "הטהורין", "אפי'", "אחד", "יעשו", "בטומאה", "לפי", "שאין", "קרבן", "ציבור", "חלוק"]
def paragraph20 : List String := ["ר\"א", "בן", "מתיא", "אומר", "אין", "היחיד", "מכריע", "את", "הציבור", "לטומאה", "שנאמר"]

def words : List String := paragraph19 ++ paragraph20
abbrev inImpurity (impure pure : Nat) : Bool := pure < impure
abbrev tipped (impure pure : Nat) : Bool := pure + 1 < impure

def inPassage (p : Person) : Bool :=
  if p = «rebbi-eleazar-b-matthias» then decide ((words.drop 28).take 4 = ["ר\"א", "בן", "מתיא", "אומר"]) else
  false

theorem textualCase (p : Nat) :
    (inPassage «rebbi-eleazar-b-matthias» = true ∧
     (words.drop 14).take 5 = ["היו", "טמאין", "עודפין", "על", "הטהורין"]) ∧
    (inImpurity (p + 1) p = true) := by
  refine ⟨by decide, ?_⟩
  simp [inImpurity]

theorem consequence (p : Nat) :
    (inPassage «rebbi-eleazar-b-matthias» = true ∧
     (words.drop 32).take 6 = ["אין", "היחיד", "מכריע", "את", "הציבור", "לטומאה"]) ∧
    (tipped (p + 1) p = false) := by
  refine ⟨by decide, ?_⟩
  simp [tipped]

end Talmud.MajorityOfOneInImpurity
