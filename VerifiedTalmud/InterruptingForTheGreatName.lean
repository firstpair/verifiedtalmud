import VerifiedTalmud.Catalog
/-! 21b:7–8. The first flag marks the response “May His great name be blessed,” the second engagement in the Account of the Chariot. The Gemara adds that the law does not follow this report. The flag records the prohibition at Sinai, which the analogy carries over to words of Torah. -/
namespace Talmud.InterruptingForTheGreatName
open Catalog

def paragraph7 : List String := ["איבעיא", "להו", "מהו", "להפסיק", "ליהא", "שמו", "הגדול", "מבורך", "כי", "אתא", "רב", "דימי", "אמר", "ר'", "יהודה", "ור\"ש", "תלמידי", "דרבי", "יוחנן", "אמרי", "לכל", "אין", "מפסיקין", "חוץ", "מן", "יהא", "שמו", "הגדול", "מבורך", "שאפילו", "עוסק", "במעשה", "מרכבה", "פוסק", "ולית", "הלכתא", "כותיה:"]
def paragraph8 : List String := ["ר'", "יהודה", "אומר", "מברך", "לפניהם", "ולאחריהם:", "למימרא", "דקסבר", "רבי", "יהודה", "בעל", "קרי", "מותר", "בדברי", "תורה", "והאמר", "ריב\"ל", "מנין", "לבעל", "קרי", "שאסור", "בדברי", "תורה", "שנאמר", "(דברים", "ד,", "ט)", "והודעתם", "לבניך", "ולבני", "בניך", "וסמיך", "ליה", "יום", "אשר", "עמדת", "וגו'", "מה", "להלן", "בעלי", "קריין", "אסורין", "אף", "כאן", "בעלי", "קריין", "אסורין"]

def words : List String := paragraph7 ++ paragraph8
abbrev interrupts (greatName _chariot : Bool) := greatName
abbrev forbiddenHere (there : Bool) := there

def inPassage (p : Person) : Bool :=
  if p = «rav-dimi» then decide ((words.drop 11).take 1 = ["דימי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 18).take 1 = ["יוחנן"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 44).take 3 = ["דקסבר", "רבי", "יהודה"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-dimi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 29).take 5 = ["שאפילו", "עוסק", "במעשה", "מרכבה", "פוסק"]) ∧
    (interrupts true c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (t : Bool) :
    (inPassage «rav-dimi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 74).take 10 = ["מה", "להלן", "בעלי", "קריין", "אסורין", "אף", "כאן", "בעלי", "קריין", "אסורין"]) ∧
    (forbiddenHere t = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.InterruptingForTheGreatName
