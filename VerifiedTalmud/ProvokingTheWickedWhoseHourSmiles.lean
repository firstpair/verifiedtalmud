import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 6b:5–7. No; the Gemara resolves the clash with Rabbi Shimon ben Yoḥai by limiting this to one’s own affairs. The flags mark good fortune and one’s own affairs. One may provoke the wicked in this world; on the resolution, in Heaven’s affairs. The second flag marks one’s own affairs. -/
namespace Talmud.ProvokingTheWickedWhoseHourSmiles
open Catalog

def paragraph5 : List String := ["ואמר", "רבי", "יצחק", "אם", "ראית", "רשע", "שהשעה", "משחקת", "לו", "אל", "תתגרה", "בו", "שנא'", "(תהלים", "לז,", "א)", "אל", "תתחר", "במרעים", "ולא", "עוד", "אלא", "שדרכיו", "מצליחין", "שנא'", "(תהלים", "י,", "ה)", "יחילו", "דרכיו", "בכל", "עת", "ולא", "עוד", "אלא", "שזוכה", "בדין", "שנאמר", "מרום", "משפטיך", "מנגדו", "ולא", "עוד", "אלא", "שרואה", "בשונאיו", "שנאמר", "כל", "צורריו", "יפיח", "בהם"]
def paragraph6 : List String := ["איני", "והאמר", "ר'", "יוחנן", "משום", "ר\"ש", "בן", "יוחי", "מותר", "להתגרות", "ברשעים", "בעולם", "הזה", "שנא'", "(משלי", "כח,", "ד)", "עוזבי", "תורה", "יהללו", "רשע", "ושומרי", "תורה", "יתגרו", "בם", "ותניא", "ר'", "דוסתאי", "בר", "מתון", "אמר", "מותר", "להתגרות", "ברשעים", "בעולם", "הזה", "ואם", "לחשך", "אדם", "לומר", "אל", "תתחר", "במרעים", "ואל", "תקנא", "בעושי", "עולה", "מי", "שלבו", "נוקפו", "אומר", "כן"]
def paragraph7 : List String := ["אלא", "אל", "תתחר", "במרעים", "להיות", "כמרעים", "ואל", "תקנא", "בעושי", "עולה", "להיות", "כעושי", "עולה", "ואומר", "(משלי", "כג,", "יז)", "אל", "יקנא", "לבך", "בחטאים", "וגו'"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev mayProvoke (hourSmiles inOwnAffairs : Bool) := !hourSmiles || !inOwnAffairs

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 0).take 3 = ["ואמר", "רבי", "יצחק"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 52).take 3 = ["והאמר", "ר'", "יוחנן"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 57).take 3 = ["בן", "יוחי", "מותר"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-dostai-b-matun» then decide ((paragraph6.drop 26).take 4 = ["ר'", "דוסתאי", "בר", "מתון"]) else
  false

theorem textualCase (o : Bool) :
    (participant «rabbi-dostai-b-matun» = true) ∧
    ((inPassage «rabbi-yitzhak» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 3).take 9 = ["אם", "ראית", "רשע", "שהשעה", "משחקת", "לו", "אל", "תתגרה", "בו"]) ∧
    (mayProvoke true o = !o)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (h : Bool) :
    (participant «rabbi-dostai-b-matun» = true) ∧
    ((inPassage «rabbi-yitzhak» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 59).take 5 = ["מותר", "להתגרות", "ברשעים", "בעולם", "הזה"]) ∧
    (mayProvoke h false = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.ProvokingTheWickedWhoseHourSmiles
