import VerifiedTalmud.Catalog
/-! 7:2:5. The outstanding obligation is assumed. The first route to payment is freedom before settlement. The second route uses assets outside the authority of the master. Compare only these two reported grounds. -/
namespace Talmud.TwoRoutesToIndependentPayment
open Catalog

def words : List String := ["לֹא", "הִסְפִּיק", "לְשַׁלֵּם", "עַד", "שֶׁנִּשְׁתַּחְרֵר", "נוֹתֵן.", "הָיוּ", "לוֹ", "נְכָסִים", "שֶׁאֵין", "לְרַבּוֹ", "רְשׁוּת", "בָּהֶן", "נוֹתֵן."]

abbrev pays441 (freed independent : Bool) := freed || independent

theorem textualCase (i : Bool) :
    ((words.drop 0).take 6 = ["לֹא", "הִסְפִּיק", "לְשַׁלֵּם", "עַד", "שֶׁנִּשְׁתַּחְרֵר", "נוֹתֵן."]) ∧
    (pays441 true i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (f : Bool) :
    ((words.drop 6).take 8 = ["הָיוּ", "לוֹ", "נְכָסִים", "שֶׁאֵין", "לְרַבּוֹ", "רְשׁוּת", "בָּהֶן", "נוֹתֵן."]) ∧
    (pays441 f true ≠ pays441 f false ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.TwoRoutesToIndependentPayment
