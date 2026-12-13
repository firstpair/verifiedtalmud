import VerifiedTalmud.Catalog
/-! 45a:19. Rav Yehuda’s report in Rav’s name places the reference to Ezekiel before the appeal to Torah. In this passage the oil for Ḥanina ben Ḥizkiya’s study follows both references. The two personal names in the patronymic occur before the three hundred jars of oil are counted. The closing clause describes the study in the upper room. -/
namespace Talmud.OilForEzekielsExposition
open Catalog

def words : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "זכור", "אותו", "האיש", "לטוב", "וחנינא", "בן", "חזקיה", "שמו", "שאלמלא", "הוא", "נגנז", "ספר", "יחזקאל", "שהיו", "דבריו", "סותרין", "דברי", "תורה", "מה", "עשה", "העלה", "שלש", "מאות", "גרבי", "שמן", "וישב", "בעלייה", "ודרשו:"]

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 2 = ["רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 3).take 3 = ["אמר", "רב", "זכור"]) else
  if p = «hananyah-b-hizkiyah-b-garon» then decide ((words.drop 9).take 3 = ["וחנינא", "בן", "חזקיה"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «hananyah-b-hizkiyah-b-garon» = true ∧
     (words.drop 13).take 10 = ["שאלמלא", "הוא", "נגנז", "ספר", "יחזקאל", "שהיו", "דבריו", "סותרין", "דברי", "תורה"] ∧
     (words.drop 25).take 5 = ["העלה", "שלש", "מאות", "גרבי", "שמן"]) ∧
    (words.idxOf "יחזקאל" < words.idxOf "תורה" ∧ words.idxOf "תורה" < words.idxOf "שמן" ∧ words.idxOf "שמן" < words.length) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «hananyah-b-hizkiyah-b-garon» = true ∧
     (words.drop 9).take 4 = ["וחנינא", "בן", "חזקיה", "שמו"] ∧
     (words.drop 26).take 7 = ["שלש", "מאות", "גרבי", "שמן", "וישב", "בעלייה", "ודרשו:"]) ∧
    (words.idxOf "וחנינא" < words.idxOf "חזקיה" ∧ words.idxOf "חזקיה" < words.idxOf "שלש" ∧ words.idxOf "שמן" < words.idxOf "בעלייה") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OilForEzekielsExposition
