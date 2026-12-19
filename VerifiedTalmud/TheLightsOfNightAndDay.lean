import VerifiedTalmud.Catalog
/-! 2a:6–9. In the discussion of Rav Huna and Rav Yehuda separate the assignment of day and night from the extent of light in a vow. Daylight and stellar illumination both count. The same description therefore permits opposite settings of the daylight flag. Read the continuation as a figure of speech about certainty versus doubt. Index Job as the cited book. In this interpretation changing the evidentiary condition changes the figure without testing a clock time. -/
namespace Talmud.TheLightsOfNightAndDay
open Catalog

def paragraph6 : List String := ["אלא", "הכי", "קאמר", "קרייה", "רחמנא", "לנהורא", "ופקדיה", "אמצותא", "דיממא", "וקרייה", "רחמנא", "לחשוכא", "ופקדיה", "אמצותא", "דלילה"]
def paragraph7 : List String := ["מיתיבי", "(תהלים", "קמח,", "ג)", "הללוהו", "כל", "כוכבי", "אור", "אלמא", "אור", "אורתא", "הוא", "הכי", "קאמר", "הללוהו", "כל", "כוכבים", "המאירים", "אלא", "מעתה", "כוכבים", "המאירים", "הוא", "דבעו", "שבוחי", "שאינן", "מאירין", "לא", "בעו", "שבוחי", "והא", "כתיב", "(תהלים", "קמח,", "ב)", "הללוהו", "כל", "צבאיו"]
def paragraph8 : List String := ["אלא", "הא", "קמ\"ל", "דאור", "דכוכבים", "נמי", "אור", "הוא", "למאי", "נפקא", "מינה", "לנודר", "מן", "האור", "(דתנן)", "הנודר", "מן", "האור", "אסור", "באורן", "של", "כוכבים"]
def paragraph9 : List String := ["מיתיבי", "(איוב", "כד,", "יד)", "לאור", "יקום", "רוצח", "יקטל", "עני", "ואביון", "ובלילה", "יהי", "כגנב"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9
def context2ap2 : List String := ["גמ׳", "מאי", "אור", "רב", "הונא", "אמר", "נגהי", "ורב", "יהודה", "אמר", "לילי", "קא", "סלקא", "דעתך", "דמאן", "דאמר", "נגהי", "נגהי", "ממש", "ומאן", "דאמר", "לילי", "לילי", "ממש"]
def context2ap9 : List String := ["מיתיבי", "(איוב", "כד,", "יד)", "לאור", "יקום", "רוצח", "יקטל", "עני", "ואביון", "ובלילה", "יהי", "כגנב"]
def context2bp1 : List String := ["הא", "מדקאמר", "ובלילה", "יהי", "כגנב", "אלמא", "אור", "יממא", "הוא", "התם", "הכי", "קאמר", "אי", "פשיטא", "לך", "מילתא", "כנהורא", "דאנפשות", "קאתי", "רוצח", "הוא", "וניתן", "להצילו", "בנפשו", "ואי", "מספקא", "לך", "מילתא", "כליליא", "יהי", "בעיניך", "כגנב", "ולא", "ניתן", "להצילו", "בנפשו"]
def light (day star : Bool) := day || star
def figure (certain : Bool) := if certain then "נהורא" else "ליליא"
def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((context2ap2.drop 3).take 2 = ["רב", "הונא"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((context2ap2.drop 7).take 2 = ["ורב", "יהודה"]) else
  if p = «book-of-job» then decide ((context2ap9.drop 1).take 3 = ["(איוב", "כד,", "יד)"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 3).take 3 = ["קרייה", "רחמנא", "לנהורא"] ∧
     (words.drop 19).take 4 = ["הללוהו", "כל", "כוכבי", "אור"] ∧
     (words.drop 50).take 3 = ["הללוהו", "כל", "צבאיו"] ∧
     (words.drop 71).take 4 = ["אסור", "באורן", "של", "כוכבים"]) ∧
    (light d (!d) = true ∧ light false d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (c : Bool) :
    (inPassage «book-of-job» = true ∧
     (words.drop 79).take 3 = ["לאור", "יקום", "רוצח"] ∧
     (words.drop 85).take 3 = ["ובלילה", "יהי", "כגנב"]) ∧
    (((context2bp1.drop 12).take 5 = ["אי", "פשיטא", "לך", "מילתא", "כנהורא"] ∧ (context2bp1.drop 24).take 5 = ["ואי", "מספקא", "לך", "מילתא", "כליליא"]) ∧ (figure c ≠ figure (!c) ∧ (figure c = "נהורא" ↔ c = true))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.TheLightsOfNightAndDay
