import VerifiedTalmud.Catalog
/-! 63a:6. The explanation at 63a:7 allows the objection that Boaz acted personally. A second example answers this unless the greeting to Gideon is itself exceptional. Model the need to go beyond both examples when the first seems private and the second specific to an angel. -/
namespace Talmud.GreetingAdditionalVerses
open Catalog

def words : List String := ["התקינו", "שיהא", "אדם", "שואל", "בשלום", "חברו", "וכו':", "מאי", "ואומר"]

def context63ap7 : List String := ["וכי", "תימא", "בעז", "מדעתיה", "דנפשיה", "קאמר", "ת\"ש", "(שופטים", "ו,", "יב)", "ה'", "עמך", "גבור", "החיל", "וכי", "תימא", "מלאך", "הוא", "דקאמר", "ליה", "לגדעון", "ת\"ש", "(משלי", "כג,", "כב)", "אל", "תבוז", "כי", "זקנה", "אמך"]
def needsFurtherSupport (privateInitiative angelSpecific : Bool) := privateInitiative && angelSpecific
def inPassage (p : Person) : Bool :=
  if p = «boaz» then decide ((context63ap7.drop 2).take 1 = ["בעז"]) else
  if p = «gideon» then decide ((context63ap7.drop 20).take 1 = ["לגדעון"]) else
  false

theorem textualCase  :
    (inPassage «boaz» = true ∧
     inPassage «gideon» = true ∧
     (words.drop 0).take 6 = ["התקינו", "שיהא", "אדם", "שואל", "בשלום", "חברו"]) ∧
    (needsFurtherSupport true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (privateAct special : Bool) :
    (inPassage «boaz» = true ∧
     inPassage «gideon» = true ∧
     (words.drop 7).take 2 = ["מאי", "ואומר"]) ∧
    (needsFurtherSupport privateAct special = true ↔ privateAct = true ∧ special = true) := by
  refine ⟨by decide, ?_⟩
  cases privateAct <;> cases special <;> decide

end Talmud.GreetingAdditionalVerses
