import VerifiedTalmud.Catalog
/-! 4b:14–17. “In abundance” is written: one man could not slaughter it all. The second argument marks a feast in abundance. Obadiah, Ahab’s majordomo, is identified with the prophet Obadiah as in Sanhedrin 39b; the seven thousand were hiding from Jezebel. Ahab’s men slaughtered for Jehoshaphat’s men, and Jehoshaphat ate what Obadiah slaughtered. -/
namespace Talmud.WhoSlaughteredForJehoshaphat
open Catalog

def paragraph14 : List String := ["ודלמא", "עובדיה", "זבח", "לרוב", "כתיב", "עובדיה", "לא", "הוה", "ספיק"]
def paragraph15 : List String := ["ודלמא", "שבעת", "אלפים", "זבוח", "דכתיב", "(מלכים", "א", "יט,", "יח)", "והשארתי", "בישראל", "שבעת", "אלפים", "כל", "הברכים", "אשר", "לא", "כרעו", "לבעל", "וגו'", "טמורי", "הוו", "מיטמרי", "מאיזבל"]
def paragraph16 : List String := ["ודלמא", "גברי", "דאחאב", "הוו", "מעלו", "לא", "ס\"ד", "דכתיב", "(משלי", "כט,", "יב)", "מושל", "מקשיב", "על", "דבר", "שקר", "כל", "משרתיו", "רשעים"]
def paragraph17 : List String := ["ודלמא", "גברי", "דיהושפט", "נמי", "לא", "הוו", "מעלו", "זבוח", "גברי", "דאחאב", "אכול", "גברי", "דיהושפט", "זבוח", "עובדיה", "אכל", "יהושפט"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17
abbrev manages (slaughterer : Person) (abundance : Bool) : Bool := !(slaughterer = «obadiah» && abundance)
abbrev ateFrom (eater : Person) : Person := if eater = «yehoshafat» then «obadiah» else «ahab»

def inPassage (p : Person) : Bool :=
  if p = «obadiah» then decide ((words.drop 1).take 1 = ["עובדיה"]) else
  if p = «jezebel» then decide ((words.drop 32).take 1 = ["מאיזבל"]) else
  if p = «ahab» then decide ((words.drop 35).take 1 = ["דאחאב"]) else
  if p = «yehoshafat» then decide ((words.drop 68).take 1 = ["יהושפט"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «obadiah» = true ∧
     inPassage «jezebel» = true ∧
     inPassage «ahab» = true ∧
     inPassage «yehoshafat» = true ∧
     (words.drop 5).take 4 = ["עובדיה", "לא", "הוה", "ספיק"]) ∧
    (manages «obadiah» a = !a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «obadiah» = true ∧
     inPassage «jezebel» = true ∧
     inPassage «ahab» = true ∧
     inPassage «yehoshafat» = true ∧
     (words.drop 65).take 4 = ["זבוח", "עובדיה", "אכל", "יהושפט"]) ∧
    (ateFrom «yehoshafat» = «obadiah») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhoSlaughteredForJehoshaphat
