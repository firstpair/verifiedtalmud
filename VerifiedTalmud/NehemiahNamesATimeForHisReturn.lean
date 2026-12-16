import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 3b:6. The preceding quotation identifies Artaxerxes and the first-person narrator Nehemiah. Nehemiah prays before stating the request for the city of his ancestors. In the narrative order the king asks about duration and return, approves the journey, and Nehemiah sets a time. The quotation gives no numerical duration. -/
namespace Talmud.NehemiahNamesATimeForHisReturn
open Catalog

def words : List String := ["ויאמר", "לי", "המלך", "על", "מה", "זה", "אתה", "מבקש", "ואתפלל", "אל", "אלהי", "השמים", "ואומר", "למלך", "אם", "על", "המלך", "טוב", "ואם", "ייטב", "עבדך", "לפניך", "אשר", "תשלחני", "אל", "יהודה", "אל", "עיר", "קברות", "אבותי", "ואבננה", "ויאמר", "לי", "המלך", "והשגל", "יושבת", "אצלו", "עד", "מתי", "יהיה", "מהלכך", "ומתי", "תשוב", "וייטב", "לפני", "המלך", "וישלחני", "ואתנה", "לו", "זמן"]

abbrev audience798 := ["question","prayer","request","duration inquiry","permission","time set"]

def inPassage (p : Person) : Bool :=
  if p = «artaxerxes» then decide ((words.drop 2).take 1 = ["המלך"]) else
  if p = «nehemiah» then decide ((words.drop 8).take 1 = ["ואתפלל"]) else
  false

theorem textualCase  :
    (inPassage «artaxerxes» = true ∧
     inPassage «nehemiah» = true ∧
     (words.drop 0).take 14 = ["ויאמר", "לי", "המלך", "על", "מה", "זה", "אתה", "מבקש", "ואתפלל", "אל", "אלהי", "השמים", "ואומר", "למלך"]) ∧
    (audience798.take 3 = ["question","prayer","request"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «artaxerxes» = true ∧
     inPassage «nehemiah» = true ∧
     (words.drop 37).take 13 = ["עד", "מתי", "יהיה", "מהלכך", "ומתי", "תשוב", "וייטב", "לפני", "המלך", "וישלחני", "ואתנה", "לו", "זמן"]) ∧
    (audience798.drop 3 = ["duration inquiry","permission","time set"] ∧ audience798.Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NehemiahNamesATimeForHisReturn
