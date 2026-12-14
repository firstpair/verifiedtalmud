import VerifiedTalmud.Catalog
/-! 9b:15–16. On the view that the handful is burned on account of what is left of the remainder, may that remainder be eaten? The first flag says it shrank before the burning, the second that the handful was burned. Ze’eiri reads “that which is left” as excluding the remainder of the remainder; Rabbi Yannai reads “of the meal offering” as one that was whole when the handful was burned. Either way the shrunken remainder is not eaten. -/
namespace Talmud.RemainderOfTheRemainder
open Catalog

def paragraph15 : List String := ["דאיבעי'", "להו", "לדברי", "האומר", "שירים", "שחסרו", "בין", "קמיצה", "להקטרה", "מקטיר", "קומץ", "עליהן", "אותן", "שירים", "מה", "הן", "באכילה"]
def paragraph16 : List String := ["אמר", "זעירי", "אמר", "קרא", "והנותרת", "ולא", "הנותרת", "מן", "הנותרת", "ורבי", "ינאי", "אמר", "מהמנחה", "מנחה", "שהיתה", "כבר:"]

def words : List String := paragraph15 ++ paragraph16
abbrev burnsHandful (partOfRemainderLeft : Bool) : Bool := partOfRemainderLeft
abbrev mayEat (shrankBeforeBurning handfulBurned : Bool) : Bool := handfulBurned && !shrankBeforeBurning

def inPassage (p : Person) : Bool :=
  if p = «zeiri» then decide ((words.drop 17).take 2 = ["אמר", "זעירי"]) else
  if p = «rabbi-yannai» then decide ((words.drop 26).take 3 = ["ורבי", "ינאי", "אמר"]) else
  false

theorem textualCase  :
    (inPassage «zeiri» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 9).take 3 = ["מקטיר", "קומץ", "עליהן"]) ∧
    (burnsHandful true = true ∧ mayEat false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h : Bool) :
    (inPassage «zeiri» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 22).take 4 = ["ולא", "הנותרת", "מן", "הנותרת"]) ∧
    (mayEat true h = false ∧ mayEat false true = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.RemainderOfTheRemainder
