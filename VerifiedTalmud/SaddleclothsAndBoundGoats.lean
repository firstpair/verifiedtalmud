import VerifiedTalmud.Catalog
/-! 52b:19–20. The flags say Rabbi Yosei’s view is followed, the animal is a ewe, and it is covered (kevunot) to protect its wool. Rabbi Yosei prohibits all of them except covered ewes; the first Tanna permits them all. The first flag says Rabbi Yehuda’s view is followed, the second that the binding is to dry the milk. He permits binding to dry the milk but not binding to save the milk, which might fall off. -/
namespace Talmud.SaddleclothsAndBoundGoats
open Catalog

def paragraph19 : List String := ["מתני׳", "חמור", "יוצא", "במרדעת", "בזמן", "שהיא", "קשורה", "בו", "זכרים", "יוצאין", "לבובין", "רחלות", "יוצאות", "שחוזות", "כבולות", "וכבונות", "העזים", "יוצאות", "צרורות", "רבי", "יוסי", "אוסר", "בכולן", "חוץ", "מן", "הרחלין", "הכבונות"]
def paragraph20 : List String := ["רבי", "יהודה", "אומר", "עזים", "יוצאות", "צרורות", "ליבש", "אבל", "לא", "לחלב:"]

def words : List String := paragraph19 ++ paragraph20
abbrev mayGoOut (yoseView ewe covered : Bool) : Bool := !yoseView || (ewe && covered)
abbrev goatBoundAllowed (yehudaView toDry : Bool) : Bool := !yehudaView || toDry

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 19).take 3 = ["רבי", "יוסי", "אוסר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 27).take 4 = ["רבי", "יהודה", "אומר", "עזים"]) else
  false

theorem textualCase (e c : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 19).take 8 = ["רבי", "יוסי", "אוסר", "בכולן", "חוץ", "מן", "הרחלין", "הכבונות"]) ∧
    (mayGoOut true true true = true ∧ mayGoOut true false c = false ∧ mayGoOut false e c = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases c <;> decide

theorem consequence (y : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 27).take 9 = ["רבי", "יהודה", "אומר", "עזים", "יוצאות", "צרורות", "ליבש", "אבל", "לא"]) ∧
    (goatBoundAllowed true false = false ∧ goatBoundAllowed y true = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.SaddleclothsAndBoundGoats
