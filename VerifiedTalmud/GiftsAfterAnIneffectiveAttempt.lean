import VerifiedTalmud.Catalog
/-! 50b:3. The rejected suggestion treats knowledge of the defect as evidence that later gifts were intended afresh. With an earlier attempt in view, knowledge alone does not remove the alternative explanation. Abaye distinguishes the case of the earlier attempt when answering Rabba about the concern voiced by Rav Huna and Rabba. Test only whether gifts can supply independent evidence, without ruling that the gifts themselves create betrothal. -/
namespace Talmud.GiftsAfterAnIneffectiveAttempt
open Catalog

def words : List String := ["ואי", "אשמעינן", "הני", "תרתי", "משום", "דבין", "פרוטה", "לפחות", "משוה", "פרוטה", "לא", "קים", "להו", "לאינשי", "אבל", "קטן", "שקידש", "הכל", "יודעין", "שאין", "קידושי", "קטן", "כלום", "אימא", "כי", "קא", "משדר", "סבלונות", "אדעתא", "דקידושי", "קא", "משדר", "קא", "משמע", "לן"]
def context50bp4 : List String := ["איתמר", "רב", "הונא", "אמר", "חוששין", "לסבלונות", "וכן", "אמר", "רבה", "חוששין", "לסבלונות", "אמר", "רבה", "ומותבינן", "אשמעתין", "אף", "על", "פי", "ששלח", "סבלונות", "לאחר", "מכאן", "אינה", "מקודשת", "אמר", "ליה", "אביי", "התם", "כדקתני", "טעמא", "שמחמת", "קידושין", "הראשונים", "שלח"]
def context50bp1 : List String := ["אינה", "מקודשת", "שמחמת", "קידושין", "הראשונים", "שלח", "וכן", "קטן", "שקידש"]
def context50bp2 : List String := ["גמ׳", "וצריכא", "דאי", "אשמעינן", "שוה", "פרוטה", "איידי", "דקא", "נפיק", "ממונא", "מיניה", "טעי", "אבל", "פחות", "משוה", "פרוטה", "אימא", "יודע", "שאין", "קידושין", "תופסין", "בפחות", "משוה", "פרוטה", "וכי", "קא", "משדר", "סבלונות", "אדעתא", "דקידושין", "קא", "משדר"]


def proposed (knows sent : Bool) := knows && sent
def independentEvidence (prior sent : Bool) := !prior && sent

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context50bp4.drop 24).take 3 = ["אמר", "ליה", "אביי"]) else
  if p = «rav-huna» then decide ((context50bp4.drop 1).take 3 = ["רב", "הונא", "אמר"]) else
  if p = «rabbah-b-nachmani» then decide ((context50bp4.drop 6).take 3 = ["וכן", "אמר", "רבה"]) else
  false

theorem knowledge (s : Bool) :
    ((context50bp1.drop 0).take 6 = ["אינה", "מקודשת", "שמחמת", "קידושין", "הראשונים", "שלח"] ∧
     (context50bp2.drop 16).take 8 = ["אימא", "יודע", "שאין", "קידושין", "תופסין", "בפחות", "משוה", "פרוטה"] ∧
     (words.drop 5).take 9 = ["דבין", "פרוטה", "לפחות", "משוה", "פרוטה", "לא", "קים", "להו", "לאינשי"] ∧
     (words.drop 14).take 9 = ["אבל", "קטן", "שקידש", "הכל", "יודעין", "שאין", "קידושי", "קטן", "כלום"]) ∧
    (proposed true s ≠ independentEvidence true s ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem distinction (s : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 23).take 12 = ["אימא", "כי", "קא", "משדר", "סבלונות", "אדעתא", "דקידושי", "קא", "משדר", "קא", "משמע", "לן"]) ∧
    (independentEvidence false s ≠ independentEvidence true s ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.GiftsAfterAnIneffectiveAttempt
