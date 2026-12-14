import VerifiedTalmud.Catalog
/-! 31b:11–13. A true flag marks the vote that released the fruit. The students attribute it to Rabban Yoḥanan ben Zakkai. A true flag marks a strip that turned white. -/
namespace Talmud.VineyardAndCrimsonStrip
open Catalog

def paragraph11 : List String := ["ותניא", "כרם", "רבעי", "היה", "לו", "לרבי", "אליעזר", "במזרח", "לוד", "בצד", "כפר", "טבי", "וביקש", "ר'", "אליעזר", "להפקירו", "לעניים"]
def paragraph12 : List String := ["אמרו", "לו", "תלמידיו", "רבי", "כבר", "נמנו", "חבריך", "עליו", "והתירוהו", "מאן", "חבריך", "רבן", "יוחנן", "בן", "זכאי"]
def paragraph13 : List String := ["רב", "נחמן", "בר", "יצחק", "אמר", "לשון", "של", "זהורית", "דתניא", "בראשונה", "היו", "קושרין", "לשון", "של", "זהורית", "על", "פתח", "אולם", "מבחוץ", "הלבין", "היו", "שמחין", "לא", "הלבין", "היו", "עצבין", "התקינו", "שיהו", "קושרין", "אותו", "על", "פתח", "אולם", "מבפנים"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev mustBring (lifted : Bool) := !lifted
abbrev joyful (whitened : Bool) := whitened

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 5).take 2 = ["לרבי", "אליעזר"]) else
  if p = «rabban-yochanan-b-zakkai» then decide ((words.drop 29).take 3 = ["יוחנן", "בן", "זכאי"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 33).take 3 = ["נחמן", "בר", "יצחק"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabban-yochanan-b-zakkai» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 21).take 5 = ["כבר", "נמנו", "חבריך", "עליו", "והתירוהו"]) ∧
    (mustBring l = false ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabban-yochanan-b-zakkai» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 51).take 3 = ["הלבין", "היו", "שמחין"]) ∧
    (joyful a ≠ joyful b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.VineyardAndCrimsonStrip
