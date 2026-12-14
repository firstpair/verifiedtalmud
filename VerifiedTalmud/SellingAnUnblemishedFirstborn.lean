import VerifiedTalmud.Catalog
/-! 7b:14–16. The flags say the Temple stands, the animal is unblemished and it is alive. Only nowadays, when the priest has a share in it; in Temple times it stands to be offered and may not be sold. Rava inferred Temple times from “alive, not slaughtered”. Rav Naḥman says the mishna teaches no such inference; it teaches that nowadays too an unblemished firstborn is sold alive, while a blemished one may be sold alive or slaughtered. -/
namespace Talmud.SellingAnUnblemishedFirstborn
open Catalog

def paragraph14 : List String := ["גמ׳", "תנן", "התם", "בכור", "מוכרין", "אותו", "תם", "חי", "ובעל", "מום", "חי", "ושחוט", "ומקדשין", "בו", "האשה", "אמר", "רב", "נחמן", "אמר", "רבה", "בר", "אבוה", "לא", "שנו", "אלא", "בזמן", "הזה", "הואיל", "ואית", "ליה", "לכהן", "זכייה", "בגוויה", "(הואיל", "ויש", "לכהן", "שותפות", "בו)", "אבל", "בזמן", "שבית", "המקדש", "קיים", "כיון", "דתם", "להקרבה", "הוא", "דקאי", "אין", "מוכרין", "אותו", "תמים", "חי"]
def paragraph15 : List String := ["איתיביה", "רבא", "לרב", "נחמן", "מוכרין", "אותו", "תמים", "חי", "חי", "אין", "שחוט", "לא", "אימת", "אילימא", "בזמן", "הזה", "מי", "איכא", "תם", "שחוט", "אלא", "פשיטא", "בזמן", "שבית", "המקדש", "קיים", "וקתני", "נמי", "מוכרין", "אותו", "תמים", "חי", "(אלמא", "אית", "ליה", "לכהן", "זכייה", "בגוויה)"]
def paragraph16 : List String := ["לא", "לעולם", "בזמן", "הזה", "מי", "קתני", "מוכרין", "אותו", "תמים", "חי", "אין", "שחוט", "לא", "הא", "גופא", "אתא", "לאשמועינן", "דבזמן", "הזה", "נמי", "מוכרין", "אותו", "תמים", "חי"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev maySell (templeStands unblemished alive : Bool) : Bool := !templeStands && (!unblemished || alive)

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 15).take 5 = ["אמר", "רב", "נחמן", "אמר", "רבה"]) else
  if p = «rabbah-b-avuha» then decide ((words.drop 19).take 5 = ["רבה", "בר", "אבוה", "לא", "שנו"]) else
  if p = «rava» then decide ((words.drop 53).take 4 = ["איתיביה", "רבא", "לרב", "נחמן"]) else
  false

theorem textualCase (u a : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     inPassage «rava» = true ∧
     (words.drop 22).take 5 = ["לא", "שנו", "אלא", "בזמן", "הזה"]) ∧
    (maySell false true true = true ∧ maySell true u a = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     inPassage «rava» = true ∧
     (words.drop 108).take 7 = ["דבזמן", "הזה", "נמי", "מוכרין", "אותו", "תמים", "חי"]) ∧
    (maySell false false a = true ∧ maySell false true false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.SellingAnUnblemishedFirstborn
