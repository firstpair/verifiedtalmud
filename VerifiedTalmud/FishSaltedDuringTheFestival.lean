import VerifiedTalmud.Catalog
/-! 11a:14–15. The first flag marks food that can be eaten during the festival, the second food that would spoil if left. The fish would spoil, so salting them is like saving goods from loss. The mishna permits pickling only what can be eaten during the festival; Rava answers that the fish were brought to be eaten and would be lost. What is neither for the festival nor at risk may not be pickled. -/
namespace Talmud.FishSaltedDuringTheFestival
open Catalog

def paragraph14 : List String := ["כבשין", "שהוא", "יכול", "לאכול", "במועד", "כובשן:", "בדיתא", "לבאי", "כוורי", "אזיל", "כולי", "עלמא", "צוד", "אייתו", "כוורא", "שרא", "להו", "רבא", "למימלח", "מינייהו"]
def paragraph15 : List String := ["אמר", "ליה", "אביי", "והא", "תנן", "כבשין", "שהוא", "יכול", "לאכול", "מהן", "במועד", "כובשן", "אמר", "ליה", "כיון", "דמעיקרא", "אדעתא", "דאכילה", "אייתינהו", "ואי", "שביק", "להו", "פסדי", "כפרקמטיא", "האבד", "דמי", "ושרי"]

def words : List String := paragraph14 ++ paragraph15
abbrev mayPickle (eatableDuringFestival wouldSpoil : Bool) := eatableDuringFestival || wouldSpoil

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 15).take 3 = ["שרא", "להו", "רבא"]) else
  if p = «abaye» then decide ((words.drop 20).take 3 = ["אמר", "ליה", "אביי"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 15).take 5 = ["שרא", "להו", "רבא", "למימלח", "מינייהו"]) ∧
    (mayPickle e true = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (s : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 25).take 7 = ["כבשין", "שהוא", "יכול", "לאכול", "מהן", "במועד", "כובשן"]) ∧
    (mayPickle true s = true ∧ mayPickle false false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.FishSaltedDuringTheFestival
