import VerifiedTalmud.Catalog
/-! 26b:3. Geviha of Bei Katil questions Rava’s distinction before Ashi in 26b:1–2. Hold the success of contact in the initially pure case fixed. Test what follows if intermingling also suffices. Compare the earlier restriction with the response for the mixture before fermentation. -/
namespace Talmud.InterminglingAndThePriorState
open Catalog

def words : List String := ["אלא", "מבלבלי", "ה\"נ", "מבלבלי:"]

def context26bp1 : List String := ["משיקו", "במים", "משהחמיץ", "אין", "משיקו", "במים", "אמר", "רבא", "לא", "שנו", "אלא", "שתמדו", "במים", "טהורים", "ונטמאו", "אבל", "טמאים", "מעיקרא", "לא"]
def context26bp2 : List String := ["אזל", "רב", "גביהה", "מבי", "כתיל", "אמרה", "לשמעתא", "קמיה", "דרב", "אשי", "מ\"ש", "טמאין", "מעיקרא", "דלא", "דאמרינן", "איידי", "דמיא", "יקירי", "שכני", "תתאי", "ופירא", "קפי", "מלעיל", "ולא", "קא", "סלקא", "להו", "השקה", "למיא", "א\"ה", "טהורים", "ולבסוף", "נטמאו", "נמי"]
abbrev reaches1914 (mixed initiallyPure : Bool) := mixed || initiallyPure
def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context26bp1.drop 7).take 1 = ["רבא"]) else
  if p = «rav-geviha-of-bei-katil» then decide ((context26bp2.drop 1).take 4 = ["רב", "גביהה", "מבי", "כתיל"]) else
  if p = «rav-ashi» then decide ((context26bp2.drop 8).take 2 = ["דרב", "אשי"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-geviha-of-bei-katil» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 0).take 2 = ["אלא", "מבלבלי"] ∧
     (words.drop 2).take 2 = ["ה\"נ", "מבלבלי:"]) ∧
    (reaches1914 m true ≠ reaches1914 m false ↔ m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (p : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-geviha-of-bei-katil» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 0).take 4 = ["אלא", "מבלבלי", "ה\"נ", "מבלבלי:"]) ∧
    (reaches1914 true p ≠ reaches1914 false p ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.InterminglingAndThePriorState
