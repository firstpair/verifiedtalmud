import VerifiedTalmud.Catalog
/-! 43b:5, 43b:17–18. Limit the classification to the passage’s criteria for priestly service among Aaron’s descendants. Both readings agree when the described prominence contains bone. The disagreement concerns the case without it. Within the historical Temple service classification, compare the mishna’s single-stroke criterion with the baraita’s additional forms. Rabbi Yosei’s reading leaves out only additional cases failing the first test. -/
namespace Talmud.TheScopeOfTwoPriestlyClassifications
open Catalog

def paragraph5 : List String := ["ובעלי", "חטרות", "ר'", "יהודה", "כו':", "דאית", "ביה", "עצם", "כולי", "עלמא", "לא", "פליגי", "דפסלא", "כי", "פליגי", "דלית", "ביה", "עצם", "מר", "סבר", "הא", "אינו", "שוה", "בזרעו", "של", "אהרן", "ומר", "סבר", "קרקורא", "דבישרא", "בעלמא", "הוא:"]
def paragraph17 : List String := ["מתני׳", "החרום", "פסול", "איזהו", "חרום", "הכוחל", "שתי", "עיניו", "כאחת", "שתי", "עיניו", "למעלה", "ושתי", "עיניו", "למטה", "עינו", "אחת", "למעלה", "ועינו", "אחת", "למטה", "רואה", "את", "החדר", "ואת", "העלייה", "כאחד", "סכי", "שמש", "והזגדן", "והצירן", "ושנשרו", "ריסי", "עיניו", "פסול", "מפני", "מראית", "העין:"]
def paragraph18 : List String := ["גמ׳", "ת\"ר", "חרום", "שחוטמו", "שקוע", "חוטמו", "סולד", "חוטמו", "בולם", "חוטמו", "נוטף", "מנין", "ת\"ל", "או", "חרום", "ר'", "יוסי", "אומר", "אין", "חרום", "אלא", "הכוחל", "שתי", "עיניו", "כאחת", "אמרו", "לו", "הפלגת"]
def words : List String := paragraph5 ++ paragraph17 ++ paragraph18

def firstRule (broader hasBone : Bool) := broader || hasBone
def secondRule (broad oneStroke otherListed : Bool) := oneStroke || (broad && otherListed)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 3).take 1 = ["יהודה"]) else
  if p = «aaron» then decide ((words.drop 25).take 1 = ["אהרן"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 86).take 1 = ["יוסי"]) else
  false

theorem scope (bone : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «aaron» = true ∧
     (words.drop 5).take 8 = ["דאית", "ביה", "עצם", "כולי", "עלמא", "לא", "פליגי", "דפסלא"] ∧
     (words.drop 13).take 5 = ["כי", "פליגי", "דלית", "ביה", "עצם"]) ∧
    (firstRule true bone ≠ firstRule false bone ↔ bone = false) := by
  refine ⟨by decide, ?_⟩
  cases bone <;> decide

theorem definition (stroke other : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 35).take 6 = ["איזהו", "חרום", "הכוחל", "שתי", "עיניו", "כאחת"] ∧
     (words.drop 88).take 7 = ["אין", "חרום", "אלא", "הכוחל", "שתי", "עיניו", "כאחת"]) ∧
    (secondRule true stroke other ≠ secondRule false stroke other ↔ stroke = false ∧ other = true) := by
  refine ⟨by decide, ?_⟩
  cases stroke <;> cases other <;> decide

end Talmud.TheScopeOfTwoPriestlyClassifications
