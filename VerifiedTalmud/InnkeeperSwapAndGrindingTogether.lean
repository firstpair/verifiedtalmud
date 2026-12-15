import VerifiedTalmud.Catalog
/-! 6b:1–2. The first flag marks food taken back from the innkeeper, the second suspicion that she swaps. She is suspected of swapping his food for hers. The first flag marks the ḥaver’s wife being impure, the second a partner who is an am ha’aretz. With such a partner she may grind only while impure. -/
namespace Talmud.InnkeeperSwapAndGrindingTogether
open Catalog

def paragraph1 : List String := ["ולעלמא", "לא", "חיישינן", "והתנן", "הנותן", "לפונדקית", "שלו", "מעשר", "את", "שהוא", "נותן", "לה", "ואת", "שהוא", "נוטל", "הימנה", "מפני", "שחשודה", "מחלפת", "התם", "נמי", "מוריא", "ואמרה", "בר", "בי", "רב", "ליכול", "חמימא", "ואנא", "איכול", "קרירא"]
def paragraph2 : List String := ["ולחלופי", "לא", "חיישינן", "והתניא", "אשת", "חבר", "טוחנת", "עם", "אשת", "עם", "הארץ", "בזמן", "שהיא", "טמאה", "אבל", "לא", "בזמן", "שהיא", "טהורה"]

def words : List String := paragraph1 ++ paragraph2
abbrev mustTithe (fromInnkeeper suspectedSwap : Bool) : Bool := !fromInnkeeper || suspectedSwap
abbrev mayGrind (haverWifeImpure amHaaretzPartner : Bool) : Bool := haverWifeImpure || !amHaaretzPartner

theorem textualCase (s : Bool) :
    ((words.drop 16).take 3 = ["מפני", "שחשודה", "מחלפת"]) ∧
    (mustTithe true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (i : Bool) :
    ((words.drop 42).take 8 = ["בזמן", "שהיא", "טמאה", "אבל", "לא", "בזמן", "שהיא", "טהורה"]) ∧
    (mayGrind i true = i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.InnkeeperSwapAndGrindingTogether
