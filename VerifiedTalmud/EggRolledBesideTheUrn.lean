import VerifiedTalmud.Catalog
/-! 38b:10–12. The first flag says the view is Rabbi Yose’s, the second that the egg is put in heated cloths. The first tanna forbids it; Rabbi Yose permits it. The first flag says the egg was roasted, the second that it was beside the urn. Rav Yosef: he is liable to a sin offering; Mar son of Ravina brings support from the mishna. -/
namespace Talmud.EggRolledBesideTheUrn
open Catalog

def paragraph10 : List String := ["מתני׳", "אין", "נותנין", "ביצה", "בצד", "המיחם", "בשביל", "שתתגלגל", "ולא", "יפקיענה", "בסודרין", "ור'", "יוסי", "מתיר", "ולא", "יטמיננה", "בחול", "ובאבק", "דרכים", "בשביל", "שתצלה"]
def paragraph11 : List String := ["מעשה", "שעשו", "אנשי", "טבריא", "והביאו", "סילון", "של", "צונן", "לתוך", "אמה", "של", "חמין", "אמרו", "להם", "חכמים", "אם", "בשבת", "כחמין", "שהוחמו", "בשבת", "ואסורין", "ברחיצה", "ובשתיה", "אם", "ביום", "טוב", "כחמין", "שהוחמו", "ביום", "טוב", "ואסורין", "ברחיצה", "ומותרין", "בשתיה:"]
def paragraph12 : List String := ["גמ׳", "איבעיא", "להו", "גלגל", "מאי", "אמר", "רב", "יוסף", "גלגל", "חייב", "חטאת", "אמר", "מר", "בריה", "דרבינא", "אף", "אנן", "נמי", "תנינא"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev permitted (yose inCloths : Bool) : Bool := inCloths && yose
abbrev liable (rolled byUrn : Bool) : Bool := rolled && byUrn

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 11).take 3 = ["ור'", "יוסי", "מתיר"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 60).take 3 = ["אמר", "רב", "יוסף"]) else
  if p = «mar-b-ravina» then decide ((words.drop 67).take 3 = ["מר", "בריה", "דרבינא"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «mar-b-ravina» = true ∧
     (words.drop 8).take 3 = ["ולא", "יפקיענה", "בסודרין"]) ∧
    (permitted y true = y) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (u : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «mar-b-ravina» = true ∧
     (words.drop 63).take 3 = ["גלגל", "חייב", "חטאת"]) ∧
    (liable true u = u) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.EggRolledBesideTheUrn
