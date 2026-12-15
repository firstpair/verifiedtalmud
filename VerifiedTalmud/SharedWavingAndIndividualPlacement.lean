import VerifiedTalmud.Catalog
/-! 93b:19–20. Count distinct participating owners for an offering subject to both acts. Assume every owner acts once and count those still needed beyond the first. -/
namespace Talmud.SharedWavingAndIndividualPlacement
open Catalog

def paragraph19 : List String := ["ובמקום", "שסומכין", "שוחטין", "תכף", "לסמיכה", "שחיטה:", "מאי", "קאמר", "הכי", "קאמר", "במקום", "שסומכין", "שוחטין", "שתכף", "לסמיכה", "שחיטה:"]
def paragraph20 : List String := ["מתני׳", "חומר", "בסמיכה", "מבתנופה", "ובתנופה", "מבסמיכה", "שאחד", "מניף", "לכל", "החברים", "ואין", "אחד", "סומך", "לכל", "החברים", "חומר", "בתנופה", "שהתנופה", "נוהגת", "בקרבנות", "היחיד", "ובקרבנות", "הצבור"]

def words : List String := paragraph19 ++ paragraph20
abbrev placement (owners participants : Nat) := participants = owners ∧ 0 < owners
abbrev waving (owners participants : Nat) := 1 ≤ participants ∧ participants ≤ owners

theorem textualCase (n : Nat) :
    ((words.drop 22).take 9 = ["שאחד", "מניף", "לכל", "החברים", "ואין", "אחד", "סומך", "לכל", "החברים"]) ∧
    (waving n 1 ∧ ¬ placement n 1 ↔ 2 ≤ n) := by
  refine ⟨by decide, ?_⟩
  unfold waving placement
  omega

theorem consequence (n k : Nat) :
    ((words.drop 17).take 3 = ["חומר", "בסמיכה", "מבתנופה"] ∧
     (words.drop 26).take 5 = ["ואין", "אחד", "סומך", "לכל", "החברים"]) ∧
    (0 < n → (placement n (1+k) ↔ k = n-1)) := by
  refine ⟨by decide, ?_⟩
  unfold placement
  omega

end Talmud.SharedWavingAndIndividualPlacement
