import VerifiedTalmud.Catalog
/-! 15b:7–9. The first flag says the man is a mourner; the second that he is in the city. The command to Ezekiel implies that other mourners are forbidden. Rav Yosef cites the baraita: the prohibition applies only in the city; on the road shoes are permitted. -/
namespace Talmud.ShoesOfTheMournerAndOstracized
open Catalog

def paragraph7 : List String := ["אבל", "אסור", "בנעילת", "הסנדל", "מדקאמר", "ליה", "רחמנא", "ליחזקאל", "(יחזקאל", "כד,", "יז)", "ונעליך", "תשים", "ברגליך", "מכלל", "דכולי", "עלמא", "אסור"]
def paragraph8 : List String := ["מנודה", "מהו", "בנעילת", "הסנדל", "אמר", "רב", "יוסף", "תא", "שמע", "כשאמרו", "אסור", "בנעילת", "הסנדל", "לא", "אמרו", "אלא", "בעיר", "אבל", "בדרך", "מותר", "הא", "כיצד", "יצא", "לדרך", "נועל", "נכנס", "לעיר", "חולץ", "וכן", "אתה", "מוצא", "במנודה", "ובאבל", "מאי", "לאו", "אכולהו", "לא", "אשארא"]
def paragraph9 : List String := ["מצורע", "מהו", "בנעילת", "הסנדל", "תיקו"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev shoesForbidden (mourner inCity : Bool) : Bool := mourner && inCity

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 22).take 3 = ["אמר", "רב", "יוסף"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 11).take 7 = ["ונעליך", "תשים", "ברגליך", "מכלל", "דכולי", "עלמא", "אסור"]) ∧
    (shoesForbidden m true = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 31).take 7 = ["לא", "אמרו", "אלא", "בעיר", "אבל", "בדרך", "מותר"]) ∧
    (shoesForbidden m false = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.ShoesOfTheMournerAndOstracized
