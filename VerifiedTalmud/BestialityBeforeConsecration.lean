import VerifiedTalmud.Catalog
/-! 28b:14–15. They are like consecrated animals whose temporary blemish preceded consecration, which cannot be redeemed for that blemish. The flag says whether the blemish is permanent; only a permanent blemish allows redemption. -/
namespace Talmud.BestialityBeforeConsecration
open Catalog

def paragraph14 : List String := ["והאי", "תנא", "מייתי", "לה", "מהכא", "דתניא", "הרובע", "והנרבע", "(וכולם)", "הם", "כקדשים", "שקדם", "מום", "עובר", "להקדשן"]
def paragraph15 : List String := ["וצריכין", "מום", "קבוע", "לפדות", "עליהן", "שנאמר", "כי", "משחתם", "בהם", "מום", "בם"]

def words : List String := paragraph14 ++ paragraph15
abbrev redeemable2346 (permanent : Bool) : Bool := permanent

theorem textualCase  :
    ((words.drop 6).take 9 = ["הרובע", "והנרבע", "(וכולם)", "הם", "כקדשים", "שקדם", "מום", "עובר", "להקדשן"]) ∧
    (redeemable2346 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    ((words.drop 15).take 5 = ["וצריכין", "מום", "קבוע", "לפדות", "עליהן"]) ∧
    (redeemable2346 p = p ∧ redeemable2346 true = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.BestialityBeforeConsecration
