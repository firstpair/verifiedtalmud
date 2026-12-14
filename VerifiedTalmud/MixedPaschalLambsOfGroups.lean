import VerifiedTalmud.Catalog
/-! 98b:11–12. Each group draws one animal and sends one member to the other group, who stipulate that whichever lamb is theirs they are registered on; two groups draw and settle two lambs. The mishna applies the same procedure to five groups: one member is drawn from each group, five in all. -/
namespace Talmud.MixedPaschalLambsOfGroups
open Catalog

def paragraph11 : List String := ["שתי", "חבורות", "שנתערבו", "פסחיהן", "אלו", "מושכין", "להן", "אחד", "ואלו", "מושכין", "להן", "אחד", "אחד", "מאלו", "בא", "לו", "אצל", "אלו", "ואחד", "מאלו", "בא", "לו", "אצל", "אלו", "וכך", "הם", "אומרים", "אם", "שלנו", "הוא", "הפסח", "הזה", "ידיך", "משוכות", "משלך", "ונמנית", "על", "שלנו", "ואם", "שלך", "הוא", "הפסח", "הזה", "ידינו", "משוכות", "משלנו", "ונמנינו", "על", "שלך"]
def paragraph12 : List String := ["וכן", "חמש", "חבורות", "של", "חמשה", "חמשה", "ושל", "עשרה", "עשרה", "מושכין", "להן", "אחד", "מכל", "חבורה", "וחבורה", "וכן", "הם", "אומרים"]

def words : List String := paragraph11 ++ paragraph12
abbrev representativesDrawn (groups : Nat) : Nat := groups
abbrev lambsSettled (groups : Nat) (eachDrawsOne : Bool) : Nat := if eachDrawsOne then groups else 0

theorem textualCase  :
    ((words.drop 4).take 8 = ["אלו", "מושכין", "להן", "אחד", "ואלו", "מושכין", "להן", "אחד"]) ∧
    (lambsSettled 2 true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 49).take 6 = ["וכן", "חמש", "חבורות", "של", "חמשה", "חמשה"]) ∧
    (representativesDrawn 5 = 5 ∧ lambsSettled 5 true = 5) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MixedPaschalLambsOfGroups
