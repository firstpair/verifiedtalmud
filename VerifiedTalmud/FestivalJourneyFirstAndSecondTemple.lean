import VerifiedTalmud.Catalog
/-! 28a:16–19. The first flag selects Abaye’s reversed reading; the second marks the First Temple period. Fifteen days is Rabban Gamliel’s interval in the cited mishna and three days is Rabbi Yehuda’s. Abaye argues that the many caravans of the First Temple period made the journey quicker. -/
namespace Talmud.FestivalJourneyFirstAndSecondTemple
open Catalog

def paragraph16 : List String := ["אמר", "רב", "יוסף", "לא", "קשיא", "כאן", "במקדש", "ראשון", "כאן", "במקדש", "שני"]
def paragraph17 : List String := ["במקדש", "ראשון", "דנפישי", "ישראל", "טובא", "דכתיב", "בהו", "(מלכים", "א", "ד,", "כ)", "יהודה", "וישראל", "רבים", "כחול", "אשר", "על", "הים", "לרוב", "בעינן", "כולי", "האי", "במקדש", "שני", "דלא", "נפישי", "ישראל", "טובא", "דכתיב", "בהו", "(עזרא", "ב,", "סד)", "כל", "הקהל", "כאחד", "ארבע", "רבוא", "אלפים", "שלש", "מאות", "וששים", "לא", "בעינן", "כולי", "האי"]
def paragraph18 : List String := ["אמר", "ליה", "אביי", "והא", "כתיב", "(נחמיה", "ז,", "עב)", "וישבו", "הכהנים", "והלוים", "וגו'", "(עזרא", "ב,", "ע)", "והמשוררים", "והשוערים", "וכל", "ישראל", "בעריהם"]
def paragraph19 : List String := ["וכיון", "דהכי", "הוא", "אפכא", "מסתברא", "מקדש", "ראשון", "דנפישי", "ישראל", "טובא", "דמצוות", "עלמא", "ומשתכחי", "שיירתא", "דאזלי", "בין", "ביממא", "ובין", "בליליא", "לא", "בעינן", "כולי", "האי", "וסגי", "בתלתא", "יומא", "מקדש", "שני", "דלא", "נפישי", "ישראל", "טובא", "ולא", "מצוות", "עלמא", "ולא", "משתכחי", "שיירתא", "דאזלי", "בין", "ביממא", "ובין", "בליליא", "בעינן", "כולי", "האי"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18 ++ paragraph19
abbrev travelDays (abayeReading firstTemple : Bool) : Nat := if firstTemple != abayeReading then 15 else 3

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 2).take 1 = ["יוסף"]) else
  if p = «abaye» then decide ((words.drop 59).take 1 = ["אביי"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 5).take 6 = ["כאן", "במקדש", "ראשון", "כאן", "במקדש", "שני"]) ∧
    (travelDays false f = 15 ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 82).take 7 = ["מקדש", "ראשון", "דנפישי", "ישראל", "טובא", "דמצוות", "עלמא"]) ∧
    (travelDays a true = 3 ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.FestivalJourneyFirstAndSecondTemple
