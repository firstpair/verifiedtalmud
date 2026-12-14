import VerifiedTalmud.Catalog
/-! 9b:15–16. The flags record being a Torah scholar and having separated from the Torah, the case Rabbi Shimon ben Yoḥai identifies. The same two conditions are required. The model does not rank the two teachings. -/
namespace Talmud.ScholarWhoLeft
open Catalog

def paragraph15 : List String := ["רבי", "שמעון", "בן", "יוחי", "אומר", "אין", "אומר", "בקרו", "גמל", "בקרו", "חזיר", "אלא", "בקרו", "טלה", "ואי", "זה", "זה", "תלמיד", "חכם", "שפירש", "מן", "התורה"]
def paragraph16 : List String := ["רבי", "יהודה", "בן", "לקיש", "אמר", "כל", "תלמיד", "חכם", "שפירש", "מן", "התורה", "עליו", "הכתוב", "אומר", "(משלי", "כז,", "ח)", "כצפור", "נודדת", "מן", "קנה", "כן", "איש", "נודד", "ממקומו", "ואומר", "(ירמיהו", "ב,", "ה)", "מה", "מצאו", "אבותיכם", "בי", "עול", "כי", "רחקו", "מעלי"]

def words : List String := paragraph15 ++ paragraph16
abbrev described (scholar left : Bool) := scholar && left

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 1).take 3 = ["שמעון", "בן", "יוחי"]) else
  if p = «rebbi-jehudah-b-laqish» then decide ((words.drop 23).take 3 = ["יהודה", "בן", "לקיש"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rebbi-jehudah-b-laqish» = true ∧
     (words.drop 14).take 8 = ["ואי", "זה", "זה", "תלמיד", "חכם", "שפירש", "מן", "התורה"]) ∧
    (described s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s l : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rebbi-jehudah-b-laqish» = true ∧
     (words.drop 27).take 6 = ["כל", "תלמיד", "חכם", "שפירש", "מן", "התורה"] ∧
     (words.drop 39).take 8 = ["כצפור", "נודדת", "מן", "קנה", "כן", "איש", "נודד", "ממקומו"]) ∧
    (described s l = true ↔ s = true ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases l <;> decide

end Talmud.ScholarWhoLeft
