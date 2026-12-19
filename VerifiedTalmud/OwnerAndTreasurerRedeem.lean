import VerifiedTalmud.Catalog
/-! 25b:1–2. Yes. And the treasurer. -/
namespace Talmud.OwnerAndTreasurerRedeem
open Catalog

def paragraph1 : List String := ["גמ׳", "ת\"ר"]
def paragraph2 : List String := ["(ויקרא", "כז,", "כ)", "אם", "לא", "יגאל", "את", "השדה", "בעלים", "(ויקרא", "כז,", "כ)", "ואם", "מכר", "את", "השדה", "גיזבר"]

def words : List String := paragraph1 ++ paragraph2
abbrev two4286 : Nat := 2

theorem textualCase  :
    ((words.drop 0).take 2 = ["גמ׳", "ת\"ר"]) ∧
    (two4286 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 6 = ["אם", "לא", "יגאל", "את", "השדה", "בעלים"]) ∧
    (two4286 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OwnerAndTreasurerRedeem
