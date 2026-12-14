import VerifiedTalmud.Catalog
/-! 38b:2–3. He put his thumb in his mouth and a finger between the strings as he sang sweetly. Hugras ben Levi has no catalog entry and is not linked. The flags mark the sweet voice and the finger technique. He held four pens between his fingers and wrote a four-letter word in one stroke; the model bounds the word by the number of pens. -/
namespace Talmud.FourPensBetweenHisFingers
open Catalog

def paragraph2 : List String := ["הוגרס", "בן", "לוי", "וכו'", "תניא", "כשהוא", "נותן", "קולו", "בנעימה", "מכניס", "גודלו", "לתוך", "פיו", "ומניח", "אצבעו", "בין", "הנימין", "עד", "שהיו", "אחיו", "הכהנים", "נזקרים", "בבת", "ראש", "לאחוריהם"]
def paragraph3 : List String := ["ת\"ר", "בן", "קמצר", "לא", "רצה", "ללמד", "על", "מעשה", "הכתב", "אמרו", "עליו", "שהיה", "נוטל", "ד'", "קולמוסין", "בין", "אצבעותיו", "ואם", "היתה", "תיבה", "של", "ד'", "אותיות", "היה", "כותבה", "בבת", "אחת", "אמרו", "לו", "מה", "ראית", "שלא", "ללמד", "כולן", "מצאו", "תשובה", "לדבריהם", "בן", "קמצר", "לא", "מצא", "תשובה", "לדבריו", "על", "הראשונים", "נאמר", "(משלי", "י,", "ז)", "זכר", "צדיק", "לברכה", "ועל", "בן", "קמצר", "וחביריו", "נאמר", "(משלי", "י,", "ז)", "ושם", "רשעים", "ירקב"]

def words : List String := paragraph2 ++ paragraph3
abbrev priestsReel (sweetVoice fingerOnStrings : Bool) := sweetVoice && fingerOnStrings
abbrev writesAtOnce (pens letters : Nat) : Prop := letters ≤ pens

def inPassage (p : Person) : Bool :=
  if p = «ben-qamsar» then decide ((words.drop 26).take 2 = ["בן", "קמצר"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «ben-qamsar» = true ∧
     (words.drop 9).take 8 = ["מכניס", "גודלו", "לתוך", "פיו", "ומניח", "אצבעו", "בין", "הנימין"]) ∧
    (priestsReel true true = true ∧ priestsReel v false = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (n : Nat) :
    (inPassage «ben-qamsar» = true ∧
     (words.drop 39).take 3 = ["קולמוסין", "בין", "אצבעותיו"]) ∧
    (writesAtOnce 4 4 ∧ (writesAtOnce 4 n → n ≤ 4)) := by
  refine ⟨by decide, ?_⟩
  unfold writesAtOnce
  omega

end Talmud.FourPensBetweenHisFingers
