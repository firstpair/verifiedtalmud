import VerifiedTalmud.Catalog
/-! 9b:11. Offering 0 is a bull, 1 a goat, 2 a commoner’s offering. The first flag says the sinner is the anointed priest, the second that he sinned before leaving office. The priest brings a bull, the Nasi a goat. The former priest still brings a bull; the former Nasi brings what a commoner brings. -/
namespace Talmud.PriestAndNasiWhoLeftOffice
open Catalog

def words : List String := ["מתני׳", "כהן", "משיח", "שחטא", "ואח\"כ", "עבר", "ממשיחותו", "וכן", "נשיא", "שחטא", "ואחר", "כך", "עבר", "מגדולתו", "כהן", "משיח", "מביא", "פר", "והנשיא", "מביא", "שעיר", "משיח", "שעבר", "ממשיחותו", "ואחר", "כך", "חטא", "וכן", "הנשיא", "שעבר", "מגדולתו", "ואח\"כ", "חטא", "כהן", "משיח", "מביא", "פר", "והנשיא", "כהדיוט:"]

abbrev offering (isPriest sinnedBeforeLeaving : Bool) : Nat := if isPriest then 0 else if sinnedBeforeLeaving then 1 else 2

theorem textualCase (s : Bool) :
    ((words.drop 14).take 7 = ["כהן", "משיח", "מביא", "פר", "והנשיא", "מביא", "שעיר"]) ∧
    (offering true s = 0 ∧ offering false true = 1) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    ((words.drop 21).take 6 = ["משיח", "שעבר", "ממשיחותו", "ואחר", "כך", "חטא"]) ∧
    (offering true false = 0 ∧ offering false false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PriestAndNasiWhoLeftOffice
