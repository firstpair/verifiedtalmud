import VerifiedTalmud.Catalog
/-! 58a:15–17. The first flag marks a bell on the neck, the second a bell woven into the garment. A neck bell may snap and be carried; a woven one may not. The first flag marks the fear that it might break and be carried, the second that it is woven. The Sages made no decree for anything woven. -/
namespace Talmud.WovenBellOnTheSlavesGarment
open Catalog

def paragraph15 : List String := ["אמר", "מר", "ולא", "בזוג", "שבצוארו", "אבל", "יוצא", "הוא", "בזוג", "שבכסותו"]
def paragraph16 : List String := ["זוג", "שבצוארו", "אמאי", "לא", "דילמא", "מיפסיק", "ואתא", "לאיתויי", "זוג", "שבכסותו", "נמי", "ליחוש", "דילמא", "מיפסיק", "ואתי", "לאיתויי"]
def paragraph17 : List String := ["הכא", "במאי", "עסקינן", "דמיחא", "ביה", "מומחא", "וכדרב", "הונא", "בריה", "דרב", "יהושע", "דאמר", "רב", "הונא", "בריה", "דרב", "יהושע", "כל", "שהוא", "ארוג", "לא", "גזרו:"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
abbrev mayGoOut (onNeck woven : Bool) := !onNeck && woven
abbrev decreed (mightBreak woven : Bool) := mightBreak && !woven

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 37).take 6 = ["דאמר", "רב", "הונא", "בריה", "דרב", "יהושע"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 26).take 6 = ["הכא", "במאי", "עסקינן", "דמיחא", "ביה", "מומחא"]) ∧
    (mayGoOut false true = true ∧ mayGoOut true w = false ∧ mayGoOut false false = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w : Bool) :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 43).take 5 = ["כל", "שהוא", "ארוג", "לא", "גזרו:"]) ∧
    (decreed true true = false ∧ decreed true false = true ∧ decreed false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.WovenBellOnTheSlavesGarment
