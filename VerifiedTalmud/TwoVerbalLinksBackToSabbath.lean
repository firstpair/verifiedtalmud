import VerifiedTalmud.Catalog
/-! 54b:10–12. Extract the two tokens before the final Sabbath reference in each clause. Reversal preserves each doubled word. Muzzling and mixed plowing both use ox. The common final word points to Sabbath. The intervening pair changes to your animal for breeding. -/
namespace Talmud.TwoVerbalLinksBackToSabbath
open Catalog

def paragraph10 : List String := ["לחסימה", "יליף", "שור", "שור", "משבת"]
def paragraph11 : List String := ["לכלאים", "אי", "כלאים", "דחרישה", "יליף", "שור", "שור", "משבת"]
def paragraph12 : List String := ["אי", "כלאים", "דהרבעה", "יליף", "בהמתך", "בהמתך", "משבת"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev linkWord104 (p : List String) := (p.reverse.drop 1).take 2

theorem textualCase  :
    ((words.drop 0).take 5 = ["לחסימה", "יליף", "שור", "שור", "משבת"] ∧
     (words.drop 5).take 8 = ["לכלאים", "אי", "כלאים", "דחרישה", "יליף", "שור", "שור", "משבת"]) ∧
    (linkWord104 paragraph10 = linkWord104 paragraph11 ∧ (linkWord104 paragraph10).length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 5 = ["דחרישה", "יליף", "שור", "שור", "משבת"] ∧
     (words.drop 15).take 5 = ["דהרבעה", "יליף", "בהמתך", "בהמתך", "משבת"]) ∧
    (paragraph11.getLast? = paragraph12.getLast? ∧ linkWord104 paragraph11 ≠ linkWord104 paragraph12) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoVerbalLinksBackToSabbath
