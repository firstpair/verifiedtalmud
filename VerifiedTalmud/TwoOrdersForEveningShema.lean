import VerifiedTalmud.Catalog
/-! 2a:6–9. Compare lying down before rising with evening before morning in the creation account. The lexical checks preserve the two different arguments. Use elapsed time from a common origin. A shift preserves order, so the reference to priestly entry supplies information beyond sequence. -/
namespace Talmud.TwoOrdersForEveningShema
open Catalog

def paragraph6 : List String := ["גמ׳", "תנא", "היכא", "קאי", "דקתני", "מאימתי"]
def paragraph7 : List String := ["ותו", "מאי", "שנא", "דתני", "בערבית", "ברישא", "לתני", "דשחרית", "ברישא"]
def paragraph8 : List String := ["תנא", "אקרא", "קאי", "דכתיב", "בשכבך", "ובקומך", "והכי", "קתני", "זמן", "קריאת", "שמע", "דשכיבה", "אימת", "משעה", "שהכהנים", "נכנסין", "לאכול", "בתרומתן"]
def paragraph9 : List String := ["ואי", "בעית", "אימא", "יליף", "מברייתו", "של", "עולם", "דכתיב", "ויהי", "ערב", "ויהי", "בקר", "יום", "אחד"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9
abbrev bedtimeOrder := (paragraph8.drop 4).take 2
abbrev creationOrder := (paragraph9.drop 8).take 4
abbrev eveningFirst (evening morning : Nat) := evening < morning

theorem textualCase  :
    ((words.drop 19).take 2 = ["בשכבך", "ובקומך"] ∧
     (words.drop 41).take 4 = ["ויהי", "ערב", "ויהי", "בקר"]) ∧
    (bedtimeOrder = ["בשכבך","ובקומך"] ∧ creationOrder = ["ויהי","ערב","ויהי","בקר"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e m : Nat) :
    ((words.drop 7).take 5 = ["מאי", "שנא", "דתני", "בערבית", "ברישא"] ∧
     (words.drop 23).take 10 = ["זמן", "קריאת", "שמע", "דשכיבה", "אימת", "משעה", "שהכהנים", "נכנסין", "לאכול", "בתרומתן"]) ∧
    (eveningFirst e m → eveningFirst (e+1) (m+1) ∧ e ≠ e+1) := by
  refine ⟨by decide, ?_⟩
  unfold eveningFirst
  omega

end Talmud.TwoOrdersForEveningShema
