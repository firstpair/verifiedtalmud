import VerifiedTalmud.Catalog
/-! 7b:1–2, 7b:5, 7b:6. For this specific derivation test the three extensions together, covering a living animal, initial exclusion and monetary sanctity. Each is needed to reproduce the whole example. Rava’s alternatives distinguish postponing completion of one act from interrupting it. Hold present commencement and no present completion fixed. Even assuming simultaneity, the further premise that separate halves can be used remains undecided. -/
namespace Talmud.LivingOfferingsAndPartialDeclarations
open Catalog

def paragraph1 : List String := ["ש\"מ", "בעלי", "חיים", "נדחים"]
def paragraph2 : List String := ["וש\"מ", "דחוי", "מעיקרא", "הוי", "דחוי", "וש\"מ", "יש", "דחוי", "בדמים"]
def paragraph5 : List String := ["את\"ל", "כל", "ביומיה", "מונה", "והולך", "הוא", "חצייך", "בפרוטה", "היום", "וחצייך", "בפרוטה", "למחר", "מהו", "כיון", "דאמר", "לה", "למחר", "פסקה", "או", "דילמא", "הכי", "קאמר", "לה", "קדושין", "מתחלו", "מהאידנא", "ומגמר", "לא", "ניגמרו", "עד", "למחר"]
def paragraph6 : List String := ["שני", "חצייך", "בפרוטה", "מהו", "הכא", "ודאי", "בחד", "זימנא", "קאמר", "לה", "או", "דילמא", "אין", "אשה", "מתקדשת", "לחצאין", "כלל", "תיקו:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph5 ++ paragraph6
def context7ap16 : List String := ["הא", "לא", "דמיא", "אלא", "להא", "דאמר", "רבי", "יוחנן", "בהמה", "של", "שני", "שותפין", "הקדיש", "חציה", "וחזר", "ולקחה", "והקדישה", "קדושה", "ואינה", "קריבה"]
def context7ap17 : List String := ["ועושה", "תמורה", "ותמורתה", "כיוצא", "בה"]
def context7ap18 : List String := ["שמע", "מינה", "תלת"]
def context7bp3 : List String := ["בעי", "רבא", "חצייך", "בחצי", "פרוטה", "וחצייך", "בחצי", "פרוטה", "מהו", "כיון", "דאמר", "לה", "חצי", "פרוטה", "פסקה", "או", "דילמא", "מונה", "והולך", "הוא"]
def obstacle (live initial money : Bool) := live && initial && money
def continuous (startsNow defers endsNow : Bool) := startsNow && (defers || endsNow)
def joint (permitsHalves together : Bool) := permitsHalves && together
def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context7bp3.drop 0).take 2 = ["בעי", "רבא"]) else
  false

theorem threeInferences (l i m : Bool) :
    ((words.drop 1).take 3 = ["בעלי", "חיים", "נדחים"] ∧
     (words.drop 5).take 8 = ["דחוי", "מעיקרא", "הוי", "דחוי", "וש\"מ", "יש", "דחוי", "בדמים"]) ∧
    (((context7ap16.drop 8).take 6 = ["בהמה", "של", "שני", "שותפין", "הקדיש", "חציה"] ∧ (context7ap17.drop 0).take 2 = ["ועושה", "תמורה"] ∧ (context7ap18.drop 0).take 3 = ["שמע", "מינה", "תלת"]) ∧ (obstacle l i m = true ↔ l = true ∧ i = true ∧ m = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases l <;> cases i <;> cases m <;> decide

theorem tomorrow (defers : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 36).take 3 = ["קדושין", "מתחלו", "מהאידנא"]) ∧
    (continuous true defers false = defers) := by
  refine ⟨by decide, ?_⟩
  cases defers <;> decide

theorem simultaneous (permits : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 44).take 4 = ["שני", "חצייך", "בפרוטה", "מהו"]) ∧
    (joint permits true = permits) := by
  refine ⟨by decide, ?_⟩
  cases permits <;> decide

end Talmud.LivingOfferingsAndPartialDeclarations
