import VerifiedTalmud.Catalog
/-! 5a:1–2. Chullin 4b:19 names Ahab and Jehoshaphat. Require an interpretation of the pledge to apply to the horses as well as the people. The Gemara questions whether reliability can supply that reading. The alternative construes the comparisons as sharing a fate. Treat trust as a separate claim. The text then offers a different argument from the two kings sitting together. -/
namespace Talmud.TheTwoKingsAndTheirHorses
open Catalog

def paragraph1 : List String := ["לא", "הוה", "מפליג", "נפשיה", "מיניה", "מנלן", "אילימא", "מדכתיב", "(מלכים", "א", "כב,", "ד)", "כמוני", "כמוך", "כעמי", "כעמך", "אלא", "מעתה", "כסוסי", "כסוסיך", "הכי", "נמי", "אלא", "מה", "דהוי", "אסוסיך", "תהוי", "אסוסי", "ה\"נ", "מאי", "דהוי", "עלך", "ועילוי", "עמך", "תיהוי", "עלי", "ועילוי", "עמי"]
def paragraph2 : List String := ["אלא", "מהכא", "(מלכים", "א", "כב,", "י)", "ומלך", "ישראל", "ויהושפט", "מלך", "יהודה", "יושבים", "איש", "על", "כסאו", "מלובשים", "בגדים", "בגורן", "פתח", "שער", "שומרון", "מאי", "גורן", "אילימא", "גורן", "ממש", "אטו", "שער", "שומרון", "גורן", "הוה", "אלא", "כי", "גורן", "דתנן", "סנהדרין", "היתה", "כחצי", "גורן", "עגולה", "כדי", "שיהו", "רואין", "זה", "את", "זה"]

def words : List String := paragraph1 ++ paragraph2
def context4bp19 : List String := ["ודלמא", "זבוח", "גברי", "דאחאב", "אכל", "אחאב", "וגבריה", "זבוח", "גברי", "דיהושפט", "אכל", "יהושפט", "וגבריה"]
abbrev commonReading1913 (people horses : Prop) := people ∧ horses
def inPassage (p : Person) : Bool :=
  if p = «ahab» then decide ((context4bp19.drop 5).take 1 = ["אחאב"]) else
  if p = «yehoshafat» then decide ((context4bp19.drop 11).take 1 = ["יהושפט"]) else
  false

theorem textualCase (p h : Prop) :
    (inPassage «ahab» = true ∧
     inPassage «yehoshafat» = true ∧
     (words.drop 12).take 4 = ["כמוני", "כמוך", "כעמי", "כעמך"] ∧
     (words.drop 18).take 2 = ["כסוסי", "כסוסיך"]) ∧
    (¬h → ¬commonReading1913 p h) := by
  refine ⟨by decide, ?_⟩
  exact fun hn both => hn both.2

theorem consequence (p h : Prop) :
    (inPassage «ahab» = true ∧
     inPassage «yehoshafat» = true ∧
     (words.drop 22).take 6 = ["אלא", "מה", "דהוי", "אסוסיך", "תהוי", "אסוסי"] ∧
     (words.drop 38).take 2 = ["אלא", "מהכא"] ∧
     (words.drop 78).take 6 = ["כדי", "שיהו", "רואין", "זה", "את", "זה"]) ∧
    (commonReading1913 p h → (∃ trust : Prop, trust ∧ commonReading1913 p h) ∧ (∃ trust : Prop, ¬trust ∧ commonReading1913 p h)) := by
  refine ⟨by decide, ?_⟩
  intro both
  exact ⟨⟨True,trivial,both⟩,⟨False,id,both⟩⟩

end Talmud.TheTwoKingsAndTheirHorses
