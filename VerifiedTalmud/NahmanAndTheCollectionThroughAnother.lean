import VerifiedTalmud.Catalog
/-! 28a:5. In the cited debt case, using a third party works for both. Personal collection alone distinguishes the two situations under the qualification quoted by Rav Nahman. Within the two-case distinction, a failed route identifies both the prior status and the lack of an intermediary. -/
namespace Talmud.NahmanAndTheCollectionThroughAnother
open Catalog

def words : List String := ["ת\"ר", "לוה", "הימנה", "בנכסי", "אביה", "אינה", "נפרעת", "אלא", "ע\"י", "אחר", "אמר", "רב", "ששת", "ואי", "אתו", "לקמן", "לדינא", "לא", "מזדקקינן", "להו", "רב", "פפא", "אמר", "שמותי", "משמתינן", "להו", "רב", "הונא", "בריה", "דרב", "יהושע", "אמר", "נגודי", "נמי", "מנגדינן", "להו", "אמר", "רב", "נחמן", "תנא", "באבל", "רבתי", "בד\"א", "שנתגרשה", "מן", "הנשואין", "אבל", "כשנתגרשה", "מן", "האירוסין", "נפרעת", "ע\"י", "עצמה", "שאין", "לבו", "גס", "בה"]

def route (married agent : Bool) := agent || !married

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 37).take 2 = ["רב", "נחמן"]) else
  if p = «rav-sheshet» then decide ((words.drop 11).take 2 = ["רב", "ששת"]) else
  if p = «rav-pappa» then decide ((words.drop 20).take 2 = ["רב", "פפא"]) else
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 26).take 5 = ["רב", "הונא", "בריה", "דרב", "יהושע"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 5).take 5 = ["אינה", "נפרעת", "אלא", "ע\"י", "אחר"] ∧
     (words.drop 47).take 6 = ["כשנתגרשה", "מן", "האירוסין", "נפרעת", "ע\"י", "עצמה"]) ∧
    (route true a ≠ route false a ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (m a : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 43).take 3 = ["שנתגרשה", "מן", "הנשואין"] ∧
     (words.drop 53).take 4 = ["שאין", "לבו", "גס", "בה"]) ∧
    (route m a = false ↔ m = true ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases a <;> decide

end Talmud.NahmanAndTheCollectionThroughAnother
