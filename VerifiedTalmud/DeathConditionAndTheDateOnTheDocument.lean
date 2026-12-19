import VerifiedTalmud.Catalog
/-! 72a:15. For a childless death record the availability of ḥalitza and of levirate marriage. Reading the later instruction as restrictive allows marriage in the opening case, where the divorce is ineffective. The ensuing distinction aligns Rav Huna with Rabbi Yosei. If the date suggests earlier effect, the first clause too can leave a doubt and bar levirate marriage. -/
namespace Talmud.DeathConditionAndTheDateOnTheDocument
open Catalog

def words : List String := ["והא", "מדסיפא", "חולצת", "מכלל", "דרישא", "יבומי", "נמי", "מיבמה", "מתני'", "כרבנן"]

def context72ap13 : List String := ["זה", "גיטך", "אם", "מתי", "לא", "אמר", "כלום:", "אמר", "רב", "הונא", "וחולצת"]
def context72ap16 : List String := ["ורב", "הונא", "דאמר", "כר'", "יוסי", "דאמר", "זמנו", "של", "שטר", "מוכיח", "עליו"]
def context72ap14 : List String := ["והא", "לא", "אמר", "כלום", "קתני", "לא", "אמר", "כלום", "דאסירא", "לעלמא", "וליבם", "נמי", "אסירא"]
def options (uncertain : Bool) := (true, !uncertain)
def doubtful (dateMatters explicitConflict : Bool) := dateMatters || explicitConflict
def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((context72ap13.drop 7).take 3 = ["אמר", "רב", "הונא"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((context72ap16.drop 3).take 2 = ["כר'", "יוסי"]) else
  false

theorem textualCase (conflict : Bool) :
    ((words.drop 1).take 9 = ["מדסיפא", "חולצת", "מכלל", "דרישא", "יבומי", "נמי", "מיבמה", "מתני'", "כרבנן"]) ∧
    (((context72ap13.drop 0).take 7 = ["זה", "גיטך", "אם", "מתי", "לא", "אמר", "כלום:"]) ∧ (options (doubtful false conflict) = (true,true) ↔ conflict = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases conflict <;> decide

theorem consequence (conflict : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 3).take 5 = ["מכלל", "דרישא", "יבומי", "נמי", "מיבמה"]) ∧
    (((context72ap13.drop 0).take 7 = ["זה", "גיטך", "אם", "מתי", "לא", "אמר", "כלום:"] ∧ (context72ap14.drop 10).take 3 = ["וליבם", "נמי", "אסירא"] ∧ (context72ap16.drop 6).take 5 = ["זמנו", "של", "שטר", "מוכיח", "עליו"]) ∧ (options (doubtful true conflict) ≠ options (doubtful false conflict) ↔ conflict = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases conflict <;> decide

end Talmud.DeathConditionAndTheDateOnTheDocument
