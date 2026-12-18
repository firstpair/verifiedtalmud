import VerifiedTalmud.Catalog
/-! 6b:13–16. In the proposed rewrite treating the two mentions alike, adjacent word positions leave no intervening detail. The argument requires an exemplar between the general terms. Compare the actual later position with the suggested interior position. -/
namespace Talmud.TheTwoPlacementsOfSpices
open Catalog

def paragraph13 : List String := ["או", "אינו", "אלא", "כלל", "בכלל", "ראשון", "ופרט", "בפרט", "ראשון", "אמרת", "לאו", "הא", "אין", "לך", "עליך", "לדון", "בלשון", "אחרון", "אלא", "בלשון", "ראשון"]
def paragraph14 : List String := ["אמר", "מר", "או", "אינו", "אלא", "כלל", "בכלל", "ראשון", "ופרט", "בפרט", "ראשון", "אמרת", "לאו", "הא", "אין", "עליך", "לדון", "מאי", "קושיא", "הכי", "קא", "קשיא", "ליה", "סמים", "בתראי", "תרי", "כי", "סמים", "קדמאי", "תרין", "הדר", "ושני", "כדשנין", "דא\"כ", "נכתוב", "קרא", "סמים", "סמים", "נטף", "ושחלת", "וחלבנה"]
def paragraph15 : List String := ["ומאי", "פרט", "בפרט", "ראשון", "הכי", "קא", "קשיא", "ליה", "מיני", "אילנות", "ילפי", "מן", "נטף", "וגידולי", "קרקע", "ילפי", "משחלת", "ולילפי", "נמי", "מלבונה", "זכה", "דאייתי", "בחד", "צד", "דניתי", "דבר", "שריחו", "נודף", "ואע\"פ", "שאין", "קוטר", "ועולה"]
def paragraph16 : List String := ["הדר", "אמר", "א\"כ", "נכתוב", "קרא", "ללבונה", "זכה", "במיצעי", "ותילף", "מינה"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16
abbrev between1305 (first item last : Nat) := first < item ∧ item < last

theorem textualCase (n i : Nat) :
    ((words.drop 3).take 6 = ["כלל", "בכלל", "ראשון", "ופרט", "בפרט", "ראשון"] ∧
     (words.drop 55).take 7 = ["נכתוב", "קרא", "סמים", "סמים", "נטף", "ושחלת", "וחלבנה"]) ∧
    (¬ between1305 n i (n + 1)) := by
  refine ⟨by decide, ?_⟩
  unfold between1305
  omega

theorem consequence (a i b f : Nat) :
    ((words.drop 79).take 4 = ["ולילפי", "נמי", "מלבונה", "זכה"] ∧
     (words.drop 97).take 7 = ["נכתוב", "קרא", "ללבונה", "זכה", "במיצעי", "ותילף", "מינה"]) ∧
    (a < i → i < b → b < f → between1305 a i b ∧ ¬ between1305 a f b) := by
  refine ⟨by decide, ?_⟩
  unfold between1305
  omega

end Talmud.TheTwoPlacementsOfSpices
