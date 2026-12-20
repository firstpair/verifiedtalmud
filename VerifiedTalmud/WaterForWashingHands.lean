import VerifiedTalmud.Catalog
/-! 91a:8. Represent only the one direction stated about the repeated practice. Bringing water is consistent with both possibilities. This is a logical test of the report, without deciding what occurred. Model the alternative as presupposing an encounter. With the husband excluded, that premise is still needed. Rav Naḥman declines to rely on the claim here and in the parallel report. The model makes no inference about the woman’s motive. -/
namespace Talmud.WaterForWashingHands
open Catalog

def words : List String := ["ההיא", "איתתא", "דכל", "יומא", "דתשמיש", "מיקדמה", "משיא", "ידיה", "לגברא", "יומא", "חד", "אתיא", "ליה", "מיא", "לממשא", "אמר", "לה", "הדא", "מילתא", "לא", "הות", "האידנא", "אמרה", "ליה", "א\"כ", "חד", "מן", "נכרים"]
def context91bp1 : List String := ["אהלויי", "דהוו", "הכא", "האידנא", "אי", "אנת", "לא", "דילמא", "מנהון", "אמר", "רב", "נחמן", "עיניה", "נתנה", "באחר", "ולית", "בה", "מששא", "במלה"]
def context91bp2 : List String := ["ההיא", "איתתא", "דלא", "הוה", "בדיחא", "דעתה", "בהדי", "גברא", "אמר", "לה", "האידנא", "מאי", "שנא", "אמרה", "ליה", "מעולם", "לא", "צערתן", "בדרך", "ארץ", "כי", "האידנא", "אמר", "לה", "לא", "הוה", "הדא", "מילתא", "האידנא", "אמרה", "ליה", "א\"כ", "הלין", "נכרים", "נפטויי", "דהוו", "הכא", "האידנא", "אי", "אנת", "לא", "דילמא", "חד", "מנהון", "אמר", "להו", "רב", "נחמן", "לא", "תשגיחון", "בה", "נותנת", "עיניה", "באחר", "הואי"]


def customFits (event water : Bool) := !event || water
def allegedOther (event husband : Bool) := event && !husband

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((context91bp1.drop 9).take 3 = ["אמר", "רב", "נחמן"]) else
  false

theorem direction :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 2).take 7 = ["דכל", "יומא", "דתשמיש", "מיקדמה", "משיא", "ידיה", "לגברא"] ∧
     (words.drop 9).take 6 = ["יומא", "חד", "אתיא", "ליה", "מיא", "לממשא"]) ∧
    (customFits false true = true ∧ customFits true true = true ∧ customFits true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem alternative (e : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (context91bp2.drop 48).take 3 = ["לא", "תשגיחון", "בה"] ∧
     (words.drop 15).take 7 = ["אמר", "לה", "הדא", "מילתא", "לא", "הות", "האידנא"] ∧
     (words.drop 24).take 4 = ["א\"כ", "חד", "מן", "נכרים"]) ∧
    (customFits e true = true ∧ (allegedOther e false = true ↔ e = true)) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.WaterForWashingHands
