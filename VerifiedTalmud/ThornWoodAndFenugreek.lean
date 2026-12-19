import VerifiedTalmud.Catalog
/-! 81a:4–6. Apply the four filters cumulatively to gathering on another field under the stated conditions. Detached wood, dry wood and uprooting all fall outside this permission. Rav Yirmeya distinguishes seed from stalks. The alternative distinguishes human food from animal fodder, with Rav Pappa using beds as evidence. Use benefit to the grower as the disputed factor, separate from an obligation to uproot mixed growth. -/
namespace Talmud.ThornWoodAndFenugreek
open Catalog

def paragraph4 : List String := ["ומלקטין", "עצים", "משדותיהם", "לא", "אמרן", "אלא", "בהיזמי", "והיגי", "אבל", "בשאר", "עצים", "לא", "ואפילו", "בהיזמי", "והיגי", "לא", "אמרן", "אלא", "במחוברין", "אבל", "בתלושין", "לא"]
def paragraph5 : List String := ["ואפי'", "במחוברין", "לא", "אמרן", "אלא", "בלח", "אבל", "ביבשים", "לא", "ובלבד", "שלא", "ישרש:"]
def paragraph6 : List String := ["ומלקטין", "עשבים", "בכל", "מקום", "חוץ", "משדה", "תלתן", "למימרא", "דתלתן", "מעלו", "לה", "עשבים", "ורמינהי", "תלתן", "שעלתה", "עם", "מיני", "עשבים", "אין", "מחייבין", "אותו", "לעקור"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
def context81ap7 : List String := ["אמר", "רב", "ירמיה", "לא", "קשיא", "כאן", "לזרע", "כאן", "לזירין", "לזרע", "קשו", "לה", "עשבים", "דמכחשי", "לה", "לזירין", "מעלי", "לה", "דכי", "קיימי", "ביני", "עשבים", "מירכבא"]
def context81ap8 : List String := ["איבעית", "אימא", "כאן", "לאדם", "כאן", "לבהמה", "דכיון", "דלבהמה", "הוא", "דזרעה", "עשבים", "נמי", "מיבעי", "לה", "ומנא", "ידעינן", "א\"ר", "פפא", "שאריה", "משארי", "לאדם", "לא", "שאריה", "משארי", "לבהמה:"]
def branches (thorn attached fresh uproot : Bool) :=
  thorn && attached && fresh && !uproot
def herbs (fenugreek benefits : Bool) := !(fenugreek && benefits)
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((context81ap7.drop 1).take 2 = ["רב", "ירמיה"]) else
  if p = «rav-pappa» then decide ((context81ap8.drop 16).take 2 = ["א\"ר", "פפא"]) else
  false

theorem textualCase (t a f u : Bool) :
    ((words.drop 5).take 3 = ["אלא", "בהיזמי", "והיגי"] ∧
     (words.drop 18).take 4 = ["במחוברין", "אבל", "בתלושין", "לא"] ∧
     (words.drop 27).take 4 = ["בלח", "אבל", "ביבשים", "לא"] ∧
     (words.drop 31).take 3 = ["ובלבד", "שלא", "ישרש:"]) ∧
    (branches t a f u = true ↔ t = true ∧ a = true ∧ f = true ∧ u = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases a <;> cases f <;> cases u <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 38).take 3 = ["חוץ", "משדה", "תלתן"] ∧
     (words.drop 47).take 5 = ["תלתן", "שעלתה", "עם", "מיני", "עשבים"] ∧
     (words.drop 52).take 4 = ["אין", "מחייבין", "אותו", "לעקור"]) ∧
    (((context81ap7.drop 5).take 4 = ["כאן", "לזרע", "כאן", "לזירין"] ∧ (context81ap8.drop 2).take 4 = ["כאן", "לאדם", "כאן", "לבהמה"]) ∧ (herbs false b = true ∧ (herbs true b = false ↔ b = true))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.ThornWoodAndFenugreek
