import VerifiedTalmud.Catalog
/-! 18a:16. Rabbi Yirmeya ben Elazar offers two faces. Rav and Shmuel divide between face and tail without assigning names to positions here. Permit either the spatial reading or an independent reading about order. Only the tail view needs the latter. Use zero for Adam or humanity, one for Eve and two for the serpent in the curse sequence. In the Flood contrast use three for the other creatures. The first position changes when the referent of punishment changes. -/
namespace Talmud.BehindAndBeforeTwoReadings
open Catalog

def words : List String := ["בשלמא", "למ\"ד", "פרצוף", "היינו", "דכתיב", "אחור", "וקדם", "צרתני", "אלא", "למ\"ד", "זנב", "מאי", "אחור", "וקדם", "צרתני"]
def context18ap15 : List String := ["א\"ר", "ירמיה", "בן", "אלעזר", "דיו", "פרצוף", "פנים", "היה", "לו", "לאדם", "הראשון", "שנאמר", "(תהלים", "קלט,", "ה)", "אחור", "וקדם", "צרתני", "כתיב", "(בראשית", "ב,", "כב)", "ויבן", "ה'", "אלהים", "את", "הצלע", "וגו'", "רב", "ושמואל", "חד", "אמר", "פרצוף", "וחד", "אמר", "זנב"]
def context18ap17 : List String := ["כדר'", "אמי", "דא\"ר", "אמי", "אחור", "למעשה", "בראשית", "וקדם", "לפורענות"]
def context18ap18 : List String := ["בשלמא", "אחור", "למעשה", "בראשית", "דלא", "איברי", "עד", "מעלי", "שבתא", "אלא", "וקדם", "לפורענות", "מאי", "היא", "אילימא", "משום", "קללה", "הא", "בתחילה", "נתקלל", "נחש", "ולבסוף", "נתקללה", "חוה", "ולבסוף", "נתקלל", "אדם"]
def context18ap19 : List String := ["אלא", "למבול", "דכתיב", "(בראשית", "ז,", "כג)", "וימח", "את", "כל", "היקום", "אשר", "על", "פני", "האדמה", "מאדם", "ועד", "בהמה", "וגו'"]


def fits (twoFaces orderReading : Bool) := twoFaces || orderReading
def firstIn (sequenceOfEvents : List Nat) := sequenceOfEvents.head? == some 0

def inPassage (p : Person) : Bool :=
  if p = «rebbi-jeremiah-b-eleazar» then decide ((context18ap15.drop 1).take 3 = ["ירמיה", "בן", "אלעזר"]) else
  if p = «adam» then decide ((context18ap15.drop 9).take 2 = ["לאדם", "הראשון"]) else
  if p = «rav» then decide ((context18ap15.drop 28).take 1 = ["רב"]) else
  if p = «shmuel-(amora)» then decide ((context18ap15.drop 29).take 1 = ["ושמואל"]) else
  if p = «rabbi-ammi» then decide ((context18ap17.drop 3).take 4 = ["אמי", "אחור", "למעשה", "בראשית"]) else
  if p = «eve» then decide ((context18ap18.drop 22).take 2 = ["נתקללה", "חוה"]) else
  false

theorem unspecified (f : Bool) :
    (inPassage «rebbi-jeremiah-b-eleazar» = true ∧
     inPassage «adam» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 3 = ["בשלמא", "למ\"ד", "פרצוף"] ∧
     (words.drop 8).take 7 = ["אלא", "למ\"ד", "זנב", "מאי", "אחור", "וקדם", "צרתני"]) ∧
    ((fits f false ≠ fits f true ↔ f = false) ∧ fits f true = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem event :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «adam» = true ∧
     inPassage «eve» = true ∧
     (context18ap19.drop 0).take 2 = ["אלא", "למבול"] ∧
     (words.drop 3).take 5 = ["היינו", "דכתיב", "אחור", "וקדם", "צרתני"]) ∧
    (firstIn [2,1,0] = false ∧ firstIn [0,3] = true ∧ [2,1,0].reverse.head? = some 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BehindAndBeforeTwoReadings
