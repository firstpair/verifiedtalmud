import VerifiedTalmud.Catalog
/-! 92a:3. Test maintenance of the rabbinic night mourning restriction only. The passage associates neglect of the Paschal offering with karet. Use false for the other sacrificial food in the comparison, where the countervailing obligation is a positive commandment. -/
namespace Talmud.NightMourningAndThePaschalException
open Catalog

def words : List String := ["גמ׳", "מ\"ט", "קא", "סבר", "אנינות", "דלילה", "דרבנן", "וגבי", "פסח", "לא", "העמידו", "דבריהם", "במקום", "כרת", "גבי", "קדשים", "העמידו", "דבריהם", "במקום", "עשה:"]

abbrev maintained (night paschal : Bool) := night && !paschal

theorem textualCase  :
    ((words.drop 4).take 3 = ["אנינות", "דלילה", "דרבנן"] ∧
     (words.drop 7).take 7 = ["וגבי", "פסח", "לא", "העמידו", "דבריהם", "במקום", "כרת"]) ∧
    (maintained true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    ((words.drop 14).take 6 = ["גבי", "קדשים", "העמידו", "דבריהם", "במקום", "עשה:"]) ∧
    (maintained true p = true ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.NightMourningAndThePaschalException
