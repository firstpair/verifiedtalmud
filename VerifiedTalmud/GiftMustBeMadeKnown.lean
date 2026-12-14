import VerifiedTalmud.Catalog
/-! 10b:6. He holds two priestly portions and gives them as one award. Each award here counts as the whole of what he held. Count one award for each teaching he valued. The second award is hypothetical in the passage. -/
namespace Talmud.GiftMustBeMadeKnown
open Catalog

def words : List String := ["רב", "חסדא", "הוה", "נקיט", "בידיה", "תרתי", "מתנתא", "דתורא", "אמר", "כל", "מאן", "דאתי", "ואמר", "לי", "שמעתתא", "חדתא", "משמיה", "דרב", "יהיבנא", "ליה", "ניהליה", "א\"ל", "רבא", "בר", "מחסיא", "הכי", "אמר", "רב", "הנותן", "מתנה", "לחבירו", "צריך", "להודיעו", "שנאמר", "לדעת", "כי", "אני", "ה'", "מקדשכם", "יהבה", "ניהליה", "אמר", "חביבין", "עלך", "שמעתתא", "דרב", "כולי", "האי", "א\"ל", "אין", "א\"ל", "היינו", "דאמר", "רב", "מילתא", "אלבישייהו", "יקירא", "א\"ל", "אמר", "רב", "הכי", "בתרייתא", "עדיפא", "לי", "מקמייתא", "ואי", "הוה", "נקיטנא", "אחריתי", "יהיבנא", "לך:"]

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 1).take 1 = ["חסדא"]) else
  if p = «rav» then decide ((words.drop 16).take 2 = ["משמיה", "דרב"]) else
  false

theorem textualCase (held given : Nat) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav» = true ∧
     (words.drop 2).take 6 = ["הוה", "נקיט", "בידיה", "תרתי", "מתנתא", "דתורא"]) ∧
    (held = 2 → given = 2 → held - given = 0) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (first second : Nat) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav» = true ∧
     (words.drop 65).take 6 = ["ואי", "הוה", "נקיטנא", "אחריתי", "יהיבנא", "לך:"]) ∧
    (first = 1 → second = 1 → first + second = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.GiftMustBeMadeKnown
