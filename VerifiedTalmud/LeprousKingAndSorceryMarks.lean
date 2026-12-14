import VerifiedTalmud.Catalog
/-! 10a:17–18. The first flag selects Rav Pappa’s view over Rava’s; the others mark a mark caused by spirits and one caused by sorcery. Rava excludes marks from spirits, Rav Pappa marks from sorcery. The flags mark that the sinner is king and that he has leprosy. Rav Avdimi bar Ḥama reads “when a king sins” to exclude a leprous king, who like Uzziah left the throne while Jotham governed. -/
namespace Talmud.LeprousKingAndSorceryMarks
open Catalog

def paragraph17 : List String := ["לא", "אם", "אמרת", "בזב", "שכן", "אין", "מטמא", "באונס", "תאמר", "בנגעים", "שמטמאין", "באונס", "תלמוד", "לומר", "אדם", "כי", "יהיה", "מן", "הדבור", "ואילך", "רבא", "אמר", "פרט", "לנגעי", "רוחות", "רב", "פפא", "אמר", "פרט", "לנגעי", "כשפים"]
def paragraph18 : List String := ["תנו", "רבנן", "אשר", "נשיא", "יחטא", "פרט", "לחולה", "משום", "דהוה", "ליה", "חולה", "אידחי", "ליה", "מנשיאותיה", "אמר", "רב", "אבדימי", "בר", "חמא", "פרט", "לנשיא", "שנצטרע", "שנאמר", "(מלכים", "ב", "טו,", "ה)", "וינגע", "ה'", "את", "המלך", "ויהי", "מצורע", "עד", "יום", "מותו", "וישב", "בבית", "החפשית", "ויותם", "בן", "המלך", "על", "הבית", "מדקאמר", "בבית", "החפשית", "מכלל", "דעד", "השתא", "עבד", "הוה"]

def words : List String := paragraph17 ++ paragraph18
abbrev excludedMark (pappaView : Bool) (spirits sorcery : Bool) : Bool := if pappaView then sorcery else spirits
abbrev bringsGoat (king leper : Bool) : Bool := king && !leper

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 20).take 5 = ["רבא", "אמר", "פרט", "לנגעי", "רוחות"]) else
  if p = «rav-pappa» then decide ((words.drop 25).take 6 = ["רב", "פפא", "אמר", "פרט", "לנגעי", "כשפים"]) else
  if p = «yotam» then decide ((words.drop 70).take 5 = ["ויותם", "בן", "המלך", "על", "הבית"]) else
  false

theorem textualCase (r s : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «yotam» = true ∧
     (words.drop 20).take 5 = ["רבא", "אמר", "פרט", "לנגעי", "רוחות"]) ∧
    (excludedMark false true s = true ∧ excludedMark true r true = true ∧ excludedMark false false true = false ∧ excludedMark true true false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases s <;> decide

theorem consequence (k l : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «yotam» = true ∧
     (words.drop 50).take 3 = ["פרט", "לנשיא", "שנצטרע"]) ∧
    (bringsGoat true true = false ∧ (bringsGoat k l = true → k = true ∧ l = false)) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases l <;> decide

end Talmud.LeprousKingAndSorceryMarks
