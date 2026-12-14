import VerifiedTalmud.Catalog
/-! 62b:9–11. Abaye quotes it to Rav Yosef. Rabbi Eliezer ben Yaakov has two bearers in the catalog and is not linked. Rav Ḥisda would not rule even on an egg in kutaḥ all the years of Rav Huna. -/
namespace Talmud.RulingInTheTeachersPlace
open Catalog

def paragraph9 : List String := ["א\"ל", "אביי", "לרב", "יוסף", "קי\"ל", "משנת", "רבי", "אליעזר", "בן", "יעקב", "קב", "ונקי", "ואמר", "רב", "יהודה", "אמר", "שמואל", "הלכה", "כרבי", "אליעזר", "בן", "יעקב"]
def paragraph10 : List String := ["מהו", "לאורויי", "במקום", "רבו"]
def paragraph11 : List String := ["א\"ל", "אפילו", "ביעתא", "בכותחא", "בעו", "מיניה", "מרב", "חסדא", "כל", "שני", "דרב", "הונא", "ולא", "אורי"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev reports (p : Person) : Option Person := if p = «rav-yehudah-b-yechezkel» then some «shmuel-(amora)» else none
abbrev mayRule (inTeachersPlace teacherAlive : Bool) := !(inTeachersPlace && teacherAlive)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 2).take 2 = ["לרב", "יוסף"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 13).take 4 = ["רב", "יהודה", "אמר", "שמואל"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 15).take 2 = ["אמר", "שמואל"]) else
  if p = «rav-chisda» then decide ((words.drop 32).take 2 = ["מרב", "חסדא"]) else
  if p = «rav-huna» then decide ((words.drop 36).take 2 = ["דרב", "הונא"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 12).take 10 = ["ואמר", "רב", "יהודה", "אמר", "שמואל", "הלכה", "כרבי", "אליעזר", "בן", "יעקב"]) ∧
    (reports «rav-yehudah-b-yechezkel» = some «shmuel-(amora)») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 34).take 6 = ["כל", "שני", "דרב", "הונא", "ולא", "אורי"]) ∧
    (mayRule true a = true ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.RulingInTheTeachersPlace
