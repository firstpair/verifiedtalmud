import VerifiedTalmud.Catalog
/-! 111a:17–19. The flags mark that the worker demanded payment and that the employer referred him to a shopkeeper or moneychanger. Only when he demanded it, and not when he was referred elsewhere. A Jewish worker is covered by both “on the same day you shall give him his wages” and “the wages shall not abide with you overnight”; a resident alien by the first only. -/
namespace Talmud.SameDayWagesAndTheResidentAlien
open Catalog

def paragraph17 : List String := ["מתני׳", "אחד", "שכר", "אדם", "ואחד", "שכר", "בהמה", "ואחד", "שכר", "כלים", "יש", "בו", "משום", "(דברים", "כד,", "טו)", "ביומו", "תתן", "שכרו", "ויש", "בו", "משום", "לא", "תלין", "פעולת", "שכיר", "אתך", "עד", "בוקר", "אימתי", "בזמן", "שתבעו", "לא", "תבעו", "אינו", "עובר", "עליו", "המחהו", "אצל", "חנוני", "או", "אצל", "שולחני", "אינו", "עובר", "עליו"]
def paragraph18 : List String := ["שכיר", "בזמנו", "נשבע", "ונוטל", "עבר", "זמנו", "אינו", "נשבע", "ונוטל", "אם", "יש", "עדים", "שתבעו", "(בזמנו)", "הרי", "זה", "נשבע", "ונוטל"]
def paragraph19 : List String := ["גר", "תושב", "יש", "בו", "משום", "ביומו", "תתן", "שכרו", "ואין", "בו", "משום", "לא", "תלין", "פעולת", "שכיר", "אתך", "עד", "בקר:"]

def words : List String := paragraph17 ++ paragraph18 ++ paragraph19
abbrev transgresses (demanded referredToShopkeeper : Bool) : Bool := demanded && !referredToShopkeeper
abbrev prohibitions (residentAlien : Bool) : Nat := if residentAlien then 1 else 2

theorem textualCase (r d : Bool) :
    ((words.drop 29).take 8 = ["אימתי", "בזמן", "שתבעו", "לא", "תבעו", "אינו", "עובר", "עליו"]) ∧
    (transgresses true false = true ∧ transgresses false r = false ∧ transgresses d true = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases d <;> decide

theorem consequence  :
    ((words.drop 64).take 13 = ["גר", "תושב", "יש", "בו", "משום", "ביומו", "תתן", "שכרו", "ואין", "בו", "משום", "לא", "תלין"]) ∧
    (prohibitions true = 1 ∧ prohibitions false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SameDayWagesAndTheResidentAlien
