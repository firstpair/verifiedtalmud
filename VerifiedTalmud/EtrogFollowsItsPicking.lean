import VerifiedTalmud.Catalog
/-! 14b:10–11. Count Tishrei as month seven and Shevat as month eleven. Tithed by its picking like a vegetable, the etrog takes the vegetable month. Only when both fall on the same side of sunset at the turn of the year. -/
namespace Talmud.EtrogFollowsItsPicking
open Catalog

def paragraph10 : List String := ["אמר", "רבה", "בר", "רב", "הונא", "השתא", "דאמר", "רבן", "גמליאל", "אתרוג", "אחר", "לקיטתו", "עישורו", "כירק", "ראש", "השנה", "שלו", "תשרי"]
def paragraph11 : List String := ["מיתיבי", "ר'", "שמעון", "בן", "אלעזר", "אומר", "ליקט", "אתרוג", "ערב", "ט\"ו", "בשבט", "עד", "שלא", "תבוא", "השמש", "וחזר", "וליקט", "משתבוא", "השמש", "אין", "תורמין", "ומעשרין", "מזה", "על", "זה", "לפי", "שאין", "תורמין", "ומעשרין", "לא", "מן", "החדש", "על", "הישן", "ולא", "מן", "הישן", "על", "החדש", "היתה", "שלישית", "נכנסת", "לרביעית", "שלישית", "מעשר", "ראשון", "ומעשר", "עני", "רביעית", "מעשר", "ראשון", "ומעשר", "שני"]

def words : List String := paragraph10 ++ paragraph11
abbrev newYearMonth (followsPicking : Bool) (treeMonth vegetableMonth : Nat) : Nat := if followsPicking then vegetableMonth else treeMonth
abbrev titheTogether (firstBeforeSunset secondBeforeSunset : Bool) := firstBeforeSunset == secondBeforeSunset

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-rav-huna» then decide ((words.drop 0).take 5 = ["אמר", "רבה", "בר", "רב", "הונא"]) else
  if p = «rabban-gamliel» then decide ((words.drop 6).take 3 = ["דאמר", "רבן", "גמליאל"]) else
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 20).take 5 = ["שמעון", "בן", "אלעזר", "אומר", "ליקט"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «rabban-gamliel» = true ∧
     inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 9).take 9 = ["אתרוג", "אחר", "לקיטתו", "עישורו", "כירק", "ראש", "השנה", "שלו", "תשרי"]) ∧
    (newYearMonth true 11 7 = 7 ∧ newYearMonth false 11 7 = 11) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «rabban-gamliel» = true ∧
     inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 47).take 10 = ["לא", "מן", "החדש", "על", "הישן", "ולא", "מן", "הישן", "על", "החדש"]) ∧
    (titheTogether a b = true ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.EtrogFollowsItsPicking
