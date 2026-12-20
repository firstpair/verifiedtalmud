import VerifiedTalmud.Catalog
/-! 4b:17. Consider the two panel sizes explicitly presented in this baraita. Compare the ordinary monetary panel with the rule for a recognized expert. Do not decide questions about any other panel’s judgment after the fact. Rav Naḥman and Rabbi Ḥiyya illustrate sole judging. Compare recognized expertise alone with also demanding authorization for effect of judgment. The adjacent example separates effect from personal liability for error. -/
namespace Talmud.ARecognizedJudgeSittingAlone
open Catalog

def words : List String := ["תנו", "רבנן", "דיני", "ממונות", "בשלשה"]
def context5ap1 : List String := ["ואם", "היה", "מומחה", "לרבים", "דן", "אפילו", "יחידי", "אמר", "רב", "נחמן", "כגון", "אנא", "דן", "דיני", "ממונות", "ביחידי", "וכן", "אמר", "ר'", "חייא", "כגון", "אנא", "דן", "דיני", "ממונות", "ביחידי"]
def context5ap2 : List String := ["איבעיא", "להו", "כגון", "אנא", "דגמירנא", "וסבירנא", "ונקיטנא", "רשותא", "אבל", "לא", "נקיט", "רשותא", "דיניה", "לא", "דינא", "או", "דילמא", "אע\"ג", "דלא", "נקיט", "רשותא", "דיניה", "דינא"]
def context5ap3 : List String := ["ת\"ש", "דמר", "זוטרא", "בריה", "דר\"נ", "דן", "דינא", "וטעה", "אתא", "לקמיה", "דרב", "יוסף", "א\"ל", "אם", "קיבלוך", "עלייהו", "לא", "תשלם", "ואי", "לא", "זיל", "שלים", "ש\"מ", "כי", "לא", "נקיט", "רשותא", "דיניה", "דינא", "ש\"מ"]


def regular (size : Nat) := decide (size = 3)
def listed (size : Nat) (recognized : Bool) :=
  regular size || (decide (size = 1) && recognized)

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((context5ap1.drop 7).take 3 = ["אמר", "רב", "נחמן"]) else
  if p = «rabbi-chiyya» then decide ((context5ap1.drop 19).take 3 = ["חייא", "כגון", "אנא"]) else
  false

theorem singleException (n : Nat) :
    ((context5ap1.drop 0).take 7 = ["ואם", "היה", "מומחה", "לרבים", "דן", "אפילו", "יחידי"] ∧
     (words.drop 2).take 3 = ["דיני", "ממונות", "בשלשה"]) ∧
    (listed n true ≠ regular n ↔ n = 1) := by
  refine ⟨by decide, ?_⟩
  simp [listed, regular] <;> omega

theorem authorization (e a : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (context5ap2.drop 8).take 7 = ["אבל", "לא", "נקיט", "רשותא", "דיניה", "לא", "דינא"] ∧
     (context5ap3.drop 22).take 7 = ["ש\"מ", "כי", "לא", "נקיט", "רשותא", "דיניה", "דינא"] ∧
     (words.drop 0).take 5 = ["תנו", "רבנן", "דיני", "ממונות", "בשלשה"]) ∧
    (listed 1 e ≠ listed 1 (e && a) ↔ e = true ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases a <;> decide

end Talmud.ARecognizedJudgeSittingAlone
