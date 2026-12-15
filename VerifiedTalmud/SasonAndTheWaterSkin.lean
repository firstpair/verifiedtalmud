import VerifiedTalmud.Catalog
/-! 48b:6–7. The flag says the verse reads “for Sason” (with ל). The heretic’s claim would hold only if the verse said “for Sason”; it says “with Sason”, meaning his skin will be the water skin. The heretic Sason has no catalog entry and is not named. Acts: 0 the water libation, 1 the wine libation, 2 a bird burnt offering when the east side is crowded, 3 any other service. Everyone ascends on the right except for these three. -/
namespace Talmud.SasonAndTheWaterSkin
open Catalog

def paragraph6 : List String := ["א\"ל", "ההוא", "מינא", "דשמיה", "ששון", "לר'", "אבהו", "עתידיתו", "דתמלו", "לי", "מים", "לעלמא", "דאתי", "דכתיב", "ושאבתם", "מים", "בששון", "א\"ל", "אי", "הוה", "כתיב", "לששון", "כדקאמרת", "השתא", "דכתיב", "בששון", "משכיה", "דההוא", "גברא", "משוינן", "ליה", "גודא", "ומלינן", "ביה", "מיא:"]
def paragraph7 : List String := ["עלה", "בכבש", "ופנה", "לשמאלו", "כו':", "ת\"ר", "כל", "העולים", "למזבח", "עולין", "דרך", "ימין", "ומקיפין", "ויורדין", "דרך", "שמאל", "חוץ", "מן", "העולה", "לשלשה", "דברים", "הללו", "שעולין", "דרך", "שמאל", "וחוזרין", "על", "העקב", "ואלו", "הן", "ניסוך", "המים", "וניסוך", "היין", "ועולת", "העוף", "כשרבתה", "במזרח:"]

def words : List String := paragraph6 ++ paragraph7
abbrev claimHolds (prefixLamed : Bool) : Bool := prefixLamed
abbrev answeredBy (p : Person) : Bool := decide (p = «rabbi-abahu»)
abbrev ascendsLeft (act : Nat) : Bool := decide (act ≤ 2)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 5).take 2 = ["לר'", "אבהו"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 17).take 9 = ["א\"ל", "אי", "הוה", "כתיב", "לששון", "כדקאמרת", "השתא", "דכתיב", "בששון"]) ∧
    (claimHolds true = true ∧ claimHolds false = false ∧ answeredBy «rabbi-abahu» = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 51).take 9 = ["חוץ", "מן", "העולה", "לשלשה", "דברים", "הללו", "שעולין", "דרך", "שמאל"]) ∧
    (ascendsLeft 0 = true ∧ ascendsLeft 1 = true ∧ ascendsLeft 2 = true ∧ ascendsLeft 3 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SasonAndTheWaterSkin
