import VerifiedTalmud.Catalog
/-! 115b:5. The first flag marks selling the carcass to a gentile, the second that it was first cooked in milk. Selling is allowed, but not cooking it in milk and then selling it. The school’s Rabbi Eliezer is not identified, so no one is named. Since the verse joins the carcass to the prohibition of meat in milk, one may not cook it in milk even in order to sell it. -/
namespace Talmud.SellTheCarcassButDoNotCookIt
open Catalog

def words : List String := ["דבי", "רבי", "אליעזר", "תנא", "(דברים", "יד,", "כא)", "לא", "תאכלו", "כל", "נבלה", "[וגו']", "אמרה", "תורה", "כשתמכרנה", "לא", "תבשלנה", "ותמכרנה"]

abbrev mayDoWithCarcass (sell cookedInMilk : Bool) : Bool := sell && !cookedInMilk

theorem textualCase  :
    ((words.drop 14).take 4 = ["כשתמכרנה", "לא", "תבשלנה", "ותמכרנה"]) ∧
    (mayDoWithCarcass true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 2 = ["אמרה", "תורה"]) ∧
    (mayDoWithCarcass true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SellTheCarcassButDoNotCookIt
