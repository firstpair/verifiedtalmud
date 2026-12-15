import VerifiedTalmud.Catalog
/-! 19b:2–4. The first flag says the atonement offering was brought, the second that she immersed. “And she shall be pure” after the atonement shows she was impure until it was brought. The first flag says he sanctified hands and feet in the morning, the second that he sanctified between garments and rites. The omission between garments does not disqualify; the morning omission does. -/
namespace Talmud.AtonementAndMorningSanctification
open Catalog

def paragraph2 : List String := ["מחוסר", "כיפורים", "מנלן", "אמר", "רב", "הונא", "אמר", "קרא", "(ויקרא", "יב,", "ח)", "וכפר", "עליה", "הכהן", "וטהרה", "טהרה", "מכלל", "שהיא", "טמאה:"]
def paragraph3 : List String := ["ושלא", "רחוץ", "ידים", "ורגלים:", "אתיא", "חוקה", "חוקה", "ממחוסר", "בגדים:"]
def paragraph4 : List String := ["ת\"ר", "כהן", "גדול", "שלא", "טבל", "ושלא", "קידש", "בין", "בגד", "לבגד", "ובין", "עבודה", "לעבודה", "ועבד", "עבודתו", "כשרה", "ואחד", "כהן", "גדול", "ואחד", "כהן", "הדיוט", "שלא", "קידש", "ידיו", "ורגליו", "שחרית", "ועבד", "עבודתו", "פסולה"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev pureNow (broughtAtonement immersed : Bool) : Bool := broughtAtonement && immersed
abbrev serviceValid (morningSanctified betweenSanctified : Bool) : Bool := morningSanctified || (morningSanctified && betweenSanctified)

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 3).take 3 = ["אמר", "רב", "הונא"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 11).take 4 = ["וכפר", "עליה", "הכהן", "וטהרה"]) ∧
    (pureNow false i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (b : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 41).take 3 = ["ועבד", "עבודתו", "כשרה"]) ∧
    (serviceValid true b = true ∧ serviceValid false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.AtonementAndMorningSanctification
