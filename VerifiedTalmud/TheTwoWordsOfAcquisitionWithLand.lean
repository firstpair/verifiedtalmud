import VerifiedTalmud.Catalog
/-! 27a:5–8. Assume a valid land transaction. The two inputs stand for by means of and acquire. Treat rental as the qualifying land transaction following the inference from Yehoshua’s tithe. Assume the required language is supplied. -/
namespace Talmud.TheTwoWordsOfAcquisitionWithLand
open Catalog

def paragraph5 : List String := ["והא", "עלה", "קתני", "זו", "היא", "ששנינו", "נכסים", "שאין", "להם", "אחריות", "נקנין", "עם", "נכסים", "שיש", "להם", "אחריות", "בכסף", "בשטר", "ובחזקה", "ש\"מ", "לא", "בעינן", "צבורים", "בה", "ש\"מ:"]
def paragraph6 : List String := ["איבעיא", "להו", "מי", "בעינן", "אגב", "או", "לא", "ת\"ש", "דקתני", "כל", "הני", "ולא", "קתני", "אגב", "ולטעמיך", "קני", "מי", "קתני"]
def paragraph7 : List String := ["אלא", "עד", "דאמר", "קני", "הכא", "נמי", "עד", "דאמר", "אגב", "והלכתא", "צבורים", "לא", "בעינן", "אגב", "וקני", "בעינן:"]
def paragraph8 : List String := ["אבעיא", "להו", "שדה", "במכר", "ומטלטלין", "במתנה", "מהו", "ת\"ש", "עישור", "שאני", "עתיד", "למוד", "נתון", "ליהושע", "ומקומו", "מושכר", "לו", "ש\"מ"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8
abbrev passes (land _piled byMeans acquire : Bool) := land && byMeans && acquire

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 71).take 2 = ["נתון", "ליהושע"]) else
  false

theorem textualCase (p a k : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 19).take 5 = ["ש\"מ", "לא", "בעינן", "צבורים", "בה"] ∧
     (words.drop 52).take 7 = ["והלכתא", "צבורים", "לא", "בעינן", "אגב", "וקני", "בעינן:"]) ∧
    (passes true p a k = true ↔ a = true ∧ k = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases a <;> cases k <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 61).take 5 = ["שדה", "במכר", "ומטלטלין", "במתנה", "מהו"] ∧
     (words.drop 71).take 5 = ["נתון", "ליהושע", "ומקומו", "מושכר", "לו"]) ∧
    (passes true p true true = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TheTwoWordsOfAcquisitionWithLand
