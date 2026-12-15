import VerifiedTalmud.Catalog
/-! 74b:14–15. The mnemonic for sacrificial food has six letters (פ נ ק ע כ ס) and that of teruma four (מ ח פ ז), one stringency per letter; sacrificial food has two more. The numbers are those of the two mnemonics, six for sacrificial food and four for teruma. Those of sacrificial food are more numerous, so sacrificial food is the stricter side, and not teruma. -/
namespace Talmud.SacredFoodOutweighsTeruma
open Catalog

def paragraph14 : List String := ["ואיפוך", "אנא", "מסתברא", "קדש", "חמור", "שכן", "פנקעכ\"ס"]
def paragraph15 : List String := ["אדרבה", "תרומה", "חמורה", "שכן", "מחפ\"ז", "הנך", "נפישן"]

def words : List String := paragraph14 ++ paragraph15
abbrev stricterSide (sacredMarks terumaMarks : Nat) : Bool := decide (terumaMarks < sacredMarks)
abbrev excess (sacredMarks terumaMarks : Nat) : Nat := sacredMarks - terumaMarks

theorem textualCase (s t : Nat) :
    ((words.drop 0).take 5 = ["ואיפוך", "אנא", "מסתברא", "קדש", "חמור"]) ∧
    (s = 6 → t = 4 → excess s t = 2) := by
  refine ⟨by decide, ?_⟩
  unfold excess
  omega

theorem consequence  :
    ((words.drop 12).take 2 = ["הנך", "נפישן"]) ∧
    (stricterSide 6 4 = true ∧ stricterSide 4 6 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SacredFoodOutweighsTeruma
