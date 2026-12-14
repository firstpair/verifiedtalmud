import VerifiedTalmud.Catalog
/-! 4b:11–14. The first flag marks a firstborn born in the wilderness and the second that the ruling follows Rabbi Yoḥanan. Outside the wilderness the firstborn is sanctified in either view; in the wilderness only on Rabbi Yoḥanan’s view. Reish Lakish learns from the verse about entering the land that the wilderness firstborns were not sanctified. With the second flag false, sanctity follows only from being outside the wilderness. -/
namespace Talmud.FirstbornInTheWilderness
open Catalog

def paragraph11 : List String := ["איתמר", "ר'", "יוחנן", "אמר", "קדשו", "בכורות", "במדבר", "וריש", "לקיש", "אמר", "לא", "קדשו", "בכורות", "במדבר"]
def paragraph12 : List String := ["ר'", "יוחנן", "אמר", "קדשו", "בכורות", "במדבר", "דרחמנא", "אמר", "ליקדשו", "כדכתיב", "(שמות", "יג,", "ב)", "קדש", "לי", "כל", "בכור"]
def paragraph13 : List String := ["וריש", "לקיש", "אמר", "לא", "קדשו", "בכורות", "במדבר", "מדכתיב", "(שמות", "יג,", "ה)", "והיה", "כי", "יביאך", "וכתיב", "בתריה", "והעברת", "מכלל", "דמעיקרא", "לא", "קדוש"]
def paragraph14 : List String := ["איתיביה", "רבי", "יוחנן", "לריש", "לקיש", "עד", "שלא", "הוקם", "המשכן", "היו", "במות", "מותרות", "ועבודה", "בבכורות", "אמר", "ליה", "באותן", "שיצאו", "ממצרים"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14
abbrev sanctified (inWilderness yochananView : Bool) := !inWilderness || yochananView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 53).take 2 = ["רבי", "יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 55).take 2 = ["לריש", "לקיש"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 17).take 6 = ["קדשו", "בכורות", "במדבר", "דרחמנא", "אמר", "ליקדשו"]) ∧
    (sanctified true y = y ∧ sanctified false y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 7).take 7 = ["וריש", "לקיש", "אמר", "לא", "קדשו", "בכורות", "במדבר"]) ∧
    (sanctified w false = !w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.FirstbornInTheWilderness
