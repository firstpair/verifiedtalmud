import VerifiedTalmud.Catalog
/-! 30b:22–23. The flags mark that the field was consecrated rather than sold and that it returns to its owner at the Jubilee. Rabbi Shimon (אר״ש, Rabbi Shimon bar Yoḥai in this baraita) reasons that the seller’s power was enhanced by the Jubilee return and so weakened here: where the field returns, borrowing to redeem is not allowed. The flags mark that the field was consecrated and that, unredeemed, it passes to the priests at the Jubilee. Because his power was diminished there, it is enhanced here: he may borrow and redeem, and redeem in halves. -/
namespace Talmud.ConsecratedFieldRedeemedInHalves
open Catalog

def paragraph22 : List String := ["אר\"ש", "מה", "טעם", "לפי", "שמצינו", "במוכר", "שדה", "אחוזה", "שיפה", "כחו", "שאם", "הגיע", "יובל", "ולא", "נגאלה", "חוזרת", "לבעלים", "ביובל", "הורע", "כחו", "שאינו", "לוה", "וגואל", "ואינו", "גואל", "לחצאין"]
def paragraph23 : List String := ["אבל", "מקדיש", "שדה", "אחוזה", "הואיל", "שהורע", "כחו", "שאם", "הגיע", "יובל", "ולא", "נגאלה", "יוצא", "לכהנים", "יפה", "כחו", "שלוה", "וגואל", "וגואל", "לחצאין"]

def words : List String := paragraph22 ++ paragraph23
abbrev mayBorrowToRedeem (consecrated returnsAtJubilee : Bool) : Bool := consecrated && !returnsAtJubilee
abbrev mayRedeemInHalves (consecrated passesToPriests : Bool) : Bool := consecrated && passesToPriests

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 0).take 1 = ["אר\"ש"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 18).take 8 = ["הורע", "כחו", "שאינו", "לוה", "וגואל", "ואינו", "גואל", "לחצאין"]) ∧
    (mayBorrowToRedeem c true = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c p : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 40).take 6 = ["יפה", "כחו", "שלוה", "וגואל", "וגואל", "לחצאין"]) ∧
    (mayRedeemInHalves c p = true ↔ c = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases p <;> decide

end Talmud.ConsecratedFieldRedeemedInHalves
