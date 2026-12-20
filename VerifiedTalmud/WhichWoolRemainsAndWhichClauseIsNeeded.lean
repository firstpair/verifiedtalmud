import VerifiedTalmud.Catalog
import VerifiedTalmud.BenefitAndTheGiftsStillPresent
/-! 138b:1, 138b:3, 138b:7, 138b:8–9. Rava compares the sale of innards. Take the priestly due as excluded from the sale. Retention by the seller is decisive for locating the gift, with exactly one party responsible. Restrict to the eligible wild animal or bird and compare only species and availability. At this level the second duty is the narrower one. Rabbi Avin and Rabbi Meyasha both allow the formula to appear without independent need in the sciatic nerve case. With no general formula available, a separate justification would be needed. Compare two sufficient explanations, special application to offspring and repetition of a standard phrase. When repetition is allowed, the wording no longer singles out the special case. -/
namespace Talmud.WhichWoolRemainsAndWhichClauseIsNeeded
open Catalog

def paragraph1 : List String := ["אלמא", "מתנות", "דכהן", "לא", "מזבין", "איניש", "הכא", "נמי", "מתנות", "דכהן", "לא", "מזבין", "איניש", "הלכך", "שייר", "המוכר", "מוכר", "חייב", "דאמר", "ליה", "לוקח", "מתנה", "דכהן", "גבך", "היא", "לא", "שייר", "לוקח", "חייב", "דאמר", "ליה", "מוכר", "מתנה", "דכהן", "לא", "זבני", "לך:"]
def paragraph3 : List String := ["מתני׳", "שילוח", "הקן", "נוהג", "בארץ", "ובחו\"ל", "בפני", "הבית", "ושלא", "בפני", "הבית", "בחולין", "אבל", "לא", "במוקדשין", "חומר", "בכסוי", "הדם", "משילוח", "הקן", "שכסוי", "הדם", "נוהג", "בחיה", "ובעוף", "במזומן", "ובשאין", "מזומן", "ושילוח", "הקן", "אינו", "נוהג", "אלא", "בעוף", "ואינו", "נוהג", "אלא", "בשאינו", "מזומן"]
def paragraph7 : List String := ["ותרוייהו", "אמרי", "כל", "היכא", "דתנן", "בחולין", "ובמוקדשים", "לצורך", "לבד", "מגיד", "הנשה", "פשיטא", "משום", "דאיקדש", "פקע", "ליה", "איסור", "גיד", "הנשה", "מיניה"]
def paragraph8 : List String := ["ולאו", "אוקימנא", "בולדות", "קדשים"]
def paragraph9 : List String := ["ומאי", "טעמא", "אוקימנא", "לאו", "משום", "דקשיא", "לן", "לא", "ליתני", "מעיקרא", "נמי", "לא", "תקשי", "לך", "איידי", "דתנא", "לצורך", "תנא", "נמי", "שלא", "לצורך:"]
def context138ap19 : List String := ["אלא", "אמר", "רבא", "האי", "תנא", "הוא", "דתנן", "אמר", "לו", "מכור", "לי", "בני", "מעיה", "של", "פרה", "זו", "והיה", "בהן", "מתנות", "נותנן", "לכהן", "ואין", "מנכה", "לו", "מן", "הדמים", "לקח", "ממנו", "במשקל", "נותנן", "לכהן", "ומנכה", "לו", "מן", "הדמים"]
def context138bp5 : List String := ["גמ׳", "רבי", "אבין", "ור'", "מיישא", "חד", "אמר", "כל", "היכא", "דתנן", "בארץ", "ובחו\"ל", "שלא", "לצורך", "לבד", "מראשית", "הגז", "לאפוקי", "מדר'", "אלעאי", "דאמר", "ראשית", "הגז", "אינו", "נוהג", "אלא", "בארץ"]
def words : List String := paragraph1 ++ paragraph3 ++ paragraph7 ++ paragraph8 ++ paragraph9

def giver (kept : Bool) := (kept, !kept)
def coverage (bird available : Bool) := (true,bird && !available)
def explain (independent formular : Bool) := independent || formular

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context138ap19.drop 1).take 2 = ["אמר", "רבא"]) else
  if p = «rabbi-avin-(ravin)» then decide ((context138bp5.drop 1).take 2 = ["רבי", "אבין"]) else
  if p = «rabbi-meyasha» then decide ((context138bp5.drop 4).take 3 = ["מיישא", "חד", "אמר"]) else
  false

theorem holder (k : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 14).take 4 = ["שייר", "המוכר", "מוכר", "חייב"] ∧
     (words.drop 25).take 4 = ["לא", "שייר", "לוקח", "חייב"]) ∧
    (((giver k).1 = true ↔ k = true) ∧ (giver k).1 ≠ (giver k).2 ∧ BenefitAndTheGiftsStillPresent.sale true false = (true,false)) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem nest (bird ready : Bool) :
    ((words.drop 52).take 5 = ["חומר", "בכסוי", "הדם", "משילוח", "הקן"] ∧
     (words.drop 65).take 11 = ["ושילוח", "הקן", "אינו", "נוהג", "אלא", "בעוף", "ואינו", "נוהג", "אלא", "בשאינו", "מזומן"]) ∧
    (coverage bird ready = (true,false) ↔ bird = false ∨ ready = true) := by
  refine ⟨by decide, ?_⟩
  cases bird <;> cases ready <;> decide

theorem exception (i : Bool) :
    (inPassage «rabbi-avin-(ravin)» = true ∧
     inPassage «rabbi-meyasha» = true ∧
     (words.drop 76).take 2 = ["ותרוייהו", "אמרי"] ∧
     (words.drop 83).take 4 = ["לצורך", "לבד", "מגיד", "הנשה"]) ∧
    ((explain i false = true ↔ i = true) ∧ explain false true = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem offspring (f : Bool) :
    (inPassage «rabbi-avin-(ravin)» = true ∧
     inPassage «rabbi-meyasha» = true ∧
     (words.drop 96).take 4 = ["ולאו", "אוקימנא", "בולדות", "קדשים"] ∧
     (words.drop 114).take 7 = ["איידי", "דתנא", "לצורך", "תנא", "נמי", "שלא", "לצורך:"]) ∧
    ((explain false f = explain true f ↔ f = true) ∧ explain true f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.WhichWoolRemainsAndWhichClauseIsNeeded
