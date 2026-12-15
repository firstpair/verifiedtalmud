import VerifiedTalmud.Catalog
/-! 24b:14–15. If its foliage is less than three handbreadths from the ground one may carry under it. heightHandbreadths is the height of the foliage. Rav Huna son of Rav Yehoshua says one may not carry there, so the foliage is not a full partition. The first flag is that the foliage forms a complete partition; the second that Rav Huna son of Rav Yehoshua’s ruling applies. -/
namespace Talmud.TreeFoliageThreeHandbreadthsHigh
open Catalog

def paragraph14 : List String := ["ת\"ש", "אילן", "המיסך", "על", "הארץ", "אם", "אין", "נופו", "גבוה", "מן", "הארץ", "שלשה", "טפחים", "מטלטלין", "תחתיו", "אמאי", "הא", "קא", "אזיל", "ואתי", "התם", "נמי", "דעביד", "ליה", "בהוצא", "ודפנא"]
def paragraph15 : List String := ["אי", "הכי", "ניטלטל", "בכוליה", "אלמה", "אמר", "רב", "הונא", "בריה", "דרב", "יהושע", "אין", "מטלטלין", "בו"]

def words : List String := paragraph14 ++ paragraph15
abbrev carryUnder (heightHandbreadths : Nat) : Bool := decide (heightHandbreadths < 3)
abbrev carryWhole (completePartition hunaView : Bool) : Bool := completePartition && !hunaView

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 32).take 5 = ["רב", "הונא", "בריה", "דרב", "יהושע"]) else
  false

theorem textualCase (h : Nat) :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 5).take 10 = ["אם", "אין", "נופו", "גבוה", "מן", "הארץ", "שלשה", "טפחים", "מטלטלין", "תחתיו"]) ∧
    (carryUnder 2 = true ∧ carryUnder (3 + h) = false) := by
  refine ⟨by decide, ?_⟩
  simp [carryUnder]

theorem consequence (c : Bool) :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 30).take 10 = ["אלמה", "אמר", "רב", "הונא", "בריה", "דרב", "יהושע", "אין", "מטלטלין", "בו"]) ∧
    (carryWhole true false = true ∧ carryWhole c true = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.TreeFoliageThreeHandbreadthsHigh
