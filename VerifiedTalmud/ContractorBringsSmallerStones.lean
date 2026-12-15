import VerifiedTalmud.Catalog
/-! 3:7:2. The flags mark a contractor, stones of shoulder size, and stones from his own property. Shoulder stones may come from anywhere, even his own property; smaller stones may not be brought by the owner. A contractor may bring stones from anywhere, even smaller than shoulder stones, whatever their origin. -/
namespace Talmud.ContractorBringsSmallerStones
open Catalog

def words : List String := ["הלכה:", "אַבְנֵי", "כֶתֶף", "בָּאוֹת", "מִכָּל", "מָקוֹם", "אֲפִילוּ", "מִתּוֹךְ", "שֶׁלּוֹ", "וְהַקּוֹבְּלָן", "מֵבִיא", "מִכָּל", "מָקוֹם", "אֲפִילוּ", "פָּחוֹת", "מֵאַבְנֵי", "כֶתֶף."]

abbrev mayBring (contractor shoulderSize fromOwn : Bool) : Bool := contractor || shoulderSize

theorem textualCase (o : Bool) :
    ((words.drop 1).take 8 = ["אַבְנֵי", "כֶתֶף", "בָּאוֹת", "מִכָּל", "מָקוֹם", "אֲפִילוּ", "מִתּוֹךְ", "שֶׁלּוֹ"]) ∧
    (mayBring false true o = true ∧ mayBring false false o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (s o : Bool) :
    ((words.drop 9).take 7 = ["וְהַקּוֹבְּלָן", "מֵבִיא", "מִכָּל", "מָקוֹם", "אֲפִילוּ", "פָּחוֹת", "מֵאַבְנֵי"]) ∧
    (mayBring true s o = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases o <;> decide

end Talmud.ContractorBringsSmallerStones
