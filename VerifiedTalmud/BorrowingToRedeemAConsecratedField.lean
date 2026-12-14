import VerifiedTalmud.Catalog
/-! 20b:15–17. The first flag says the owner’s position is strengthened at the Jubilee (the field returns to him), the second that he consecrated rather than sold it. The seller’s strength at the Jubilee is balanced by weakness now: no borrowing, no partial redemption. Plain Rabbi Shimon of the baraita is taken to be Rabbi Shimon ben Yoḥai. His position is weakened at the Jubilee, when the field goes to the priests, so he is strengthened now: he may borrow and redeem, and redeem by halves. -/
namespace Talmud.BorrowingToRedeemAConsecratedField
open Catalog

def paragraph15 : List String := ["א\"ל", "ממדרשו", "של", "ר\"ש", "נשמע", "שלוה", "וגואל", "וגואל", "לחצאין", "דתניא", "(ויקרא", "כז,", "יט)", "אם", "גאל", "יגאל", "מלמד", "שלוה", "וגואל", "וגואל", "לחצאין"]
def paragraph16 : List String := ["אמר", "ר\"ש", "מה", "טעם", "לפי", "שמצינו", "במוכר", "שדה", "אחוזה", "שיפה", "כחו", "שאם", "הגיע", "יובל", "ולא", "נגאלה", "חוזרת", "לבעליה", "ביובל", "הורע", "כחו", "שאינו", "לוה", "וגואל", "וגואל", "לחצאין"]
def paragraph17 : List String := ["מקדיש", "שהורע", "כחו", "שאם", "הגיע", "יובל", "ולא", "נגאלה", "יוצאה", "לכהנים", "ביובל", "יפה", "כחו", "שלוה", "וגואל", "וגואל", "לחצאין"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
abbrev mayBorrow (enhancedAtJubilee consecrated : Bool) : Bool := consecrated && !enhancedAtJubilee

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 21).take 4 = ["אמר", "ר\"ש", "מה", "טעם"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 40).take 5 = ["הורע", "כחו", "שאינו", "לוה", "וגואל"]) ∧
    (mayBorrow true false = false ∧ mayBorrow true c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (x : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 47).take 3 = ["מקדיש", "שהורע", "כחו"]) ∧
    (mayBorrow false true = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.BorrowingToRedeemAConsecratedField
