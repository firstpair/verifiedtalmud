import VerifiedTalmud.Catalog
/-! 106b:6–7. A true flag means the animal can be reached in a single lunge. A true flag means a ruling in his favour was issued, which implies that others disagree. -/
namespace Talmud.SmallEnclosureTests
open Catalog

def paragraph6 : List String := ["היכי", "דמי", "ביבר", "גדול", "היכי", "דמי", "ביבר", "קטן", "אמר", "רב", "אשי", "כל", "היכא", "דרהיט", "בתריה", "ומטי", "לה", "בחד", "שיחייא", "ביבר", "קטן", "ואידך", "ביבר", "גדול", "אי", "נמי", "כל", "היכא", "דנפיל", "טולא", "דכתלים", "אהדדי", "ביבר", "קטן", "ואידך", "ביבר", "גדול", "ואי", "נמי", "כל", "היכא", "דליכא", "עוקצי", "עוקצי", "ביבר", "קטן", "ואידך", "ביבר", "גדול:"]
def paragraph7 : List String := ["רשב\"ג", "אומר", "וכו':", "אמר", "רב", "יוסף", "אמר", "רב", "יהודה", "אמר", "שמואל", "הלכה", "כרבן", "שמעון", "בן", "גמליאל", "אמר", "ליה", "אביי", "הלכה", "מכלל", "דפליגי", "א\"ל", "מאי", "נפקא", "לך", "מינה", "א\"ל", "גמרא", "גמור", "זמורתא", "תהא"]

def words : List String := paragraph6 ++ paragraph7
abbrev smallPen (oneLunge : Bool) := oneLunge
abbrev disputed (ruledLike : Bool) := ruledLike

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 10).take 1 = ["אשי"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 54).take 1 = ["יוסף"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 57).take 1 = ["יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 59).take 1 = ["שמואל"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 62).take 3 = ["שמעון", "בן", "גמליאל"]) else
  if p = «abaye» then decide ((words.drop 67).take 1 = ["אביי"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 11).take 10 = ["כל", "היכא", "דרהיט", "בתריה", "ומטי", "לה", "בחד", "שיחייא", "ביבר", "קטן"]) ∧
    (smallPen l = true ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (r : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 68).take 3 = ["הלכה", "מכלל", "דפליגי"]) ∧
    (disputed r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.SmallEnclosureTests
