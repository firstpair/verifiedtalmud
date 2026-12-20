import VerifiedTalmud.Catalog
/-! 75b:12, 75b:13. Assume new witnesses eventually establish the conduct after the first pair is discredited. In the proposed dispute the thief volunteered the slaughter or sale. The Rabbis can separate this from the prompted admission of theft. The first explanation distinguishes prompted theft from unprompted slaughter. Rav Aḥa son of Rav Ika offers another reading involving refutability of testimony, so the model is confined to the first explanation. -/
namespace Talmud.AdmissionAfterTheFirstAccusation
open Catalog

def paragraph12 : List String := ["אלא", "מילתא", "אחריתי", "איכא", "בינייהו", "כגון", "דאתו", "בי", "תרי", "אמרי", "ליה", "גנבת", "אמר", "להו", "אין", "גנבתי", "וטבחתי", "ומכרתי", "מיהו", "לא", "בפניכם", "גנבתי", "ואייתי", "סהדי", "ואזמינהו", "דלא", "באפייהו", "גנב", "ואייתי", "בעל", "הבית", "סהדי", "ואסהידו", "ביה", "דגנב", "וטבח", "ומכר"]
def paragraph13 : List String := ["ובהודאת", "טביחה", "קמיפלגי"]
def context75bp15 : List String := ["וסומכוס", "סבר", "כיון", "דהודאה", "דגניבה", "מחמת", "עדים", "הוא", "דקא", "מודה", "דטביחה", "לאו", "הודאה"]
def context75bp17 : List String := ["אמר", "רב", "אחא", "בריה", "דרב", "איקא", "לא", "דכולי", "עלמא", "הודאה", "דטביחה", "לאו", "הודאה", "היא"]
def context75bp14 : List String := ["דרבנן", "סברי", "אע\"ג", "דהודאה", "דגניבה", "מחמת", "עדים", "הוא", "דקא", "מודה", "הודאה", "דטביחה", "הודאה", "היא", "ופטור"]
def context75bp18 : List String := ["אלא", "בעדות", "שאי", "אתה", "יכול", "להזימה", "קמיפלגי", "כגון", "דאתו", "סהדי", "ואמרי", "ליה", "גנבת", "ואמר", "להו", "גנבתי", "וטבחתי", "ומכרתי", "מיהו", "לא", "בפניכם", "גנבתי", "אלא", "בפני", "פלוני", "ופלוני", "ואייתי", "סהדי", "ואזמינהו", "דלא", "באפייהו", "גנב", "ואתו", "פלוני", "ופלוני", "ואסהידו", "ביה", "דגנב", "וטבח", "ומכר"]
def words : List String := paragraph12 ++ paragraph13

def exempt (independent theftPrompted slaughterPrompted : Bool) :=
  !slaughterPrompted && (independent || !theftPrompted)

def inPassage (p : Person) : Bool :=
  if p = «sumkhos» then decide ((context75bp15.drop 0).take 2 = ["וסומכוס", "סבר"]) else
  if p = «rav-aha-b-rav-iqa» then decide ((context75bp17.drop 0).take 6 = ["אמר", "רב", "אחא", "בריה", "דרב", "איקא"]) else
  false

theorem intervening (theft : Bool) :
    (inPassage «sumkhos» = true ∧
     (context75bp14.drop 10).take 5 = ["הודאה", "דטביחה", "הודאה", "היא", "ופטור"] ∧
     (words.drop 14).take 8 = ["אין", "גנבתי", "וטבחתי", "ומכרתי", "מיהו", "לא", "בפניכם", "גנבתי"] ∧
     (words.drop 28).take 4 = ["ואייתי", "בעל", "הבית", "סהדי"]) ∧
    ((exempt true theft false ≠ exempt false theft false ↔ theft = true) ∧ exempt true theft false = true) := by
  refine ⟨by decide, ?_⟩
  cases theft <;> decide

theorem disagreement (theft sale : Bool) :
    (inPassage «sumkhos» = true ∧
     inPassage «rav-aha-b-rav-iqa» = true ∧
     (context75bp18.drop 1).take 6 = ["בעדות", "שאי", "אתה", "יכול", "להזימה", "קמיפלגי"] ∧
     (words.drop 37).take 3 = ["ובהודאת", "טביחה", "קמיפלגי"]) ∧
    (exempt true theft sale ≠ exempt false theft sale ↔ theft = true ∧ sale = false) := by
  refine ⟨by decide, ?_⟩
  cases theft <;> cases sale <;> decide

end Talmud.AdmissionAfterTheFirstAccusation
