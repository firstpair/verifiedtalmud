import VerifiedTalmud.Catalog
/-! 93a:1–2. Assuming prior fitness and holding the other conditions fixed, compare a reading that admits simultaneous contact with one requiring contact before disqualification. In discrete time, a one-step delay changes the inclusive verdict alone exactly when the previous contact coincided with disqualification. -/
namespace Talmud.RamiAndTheTimingOfDisqualification
open Catalog

def paragraph1 : List String := ["בעא", "מיניה", "רמי", "בר", "חמא", "מרב", "חסדא", "ניתז", "על", "בגד", "טמא", "מהו", "אמר", "רב", "הונא", "בריה", "דרב", "יהושע", "מדקמיבעיא", "ליה", "הכי", "ש\"מ", "היתה", "לה", "שעת", "הכושר", "ונפסלה", "אין", "דמה", "טעון", "כיבוס"]
def paragraph2 : List String := ["ה\"מ", "בזה", "אחר", "זה", "אבל", "בבת", "אחת", "לא", "או", "דלמא", "לא", "שנא", "א\"ל", "פלוגתא", "דר\"א", "ורבנן", "אליבא", "דרבה", "וכדקא", "מתריץ", "אביי"]

def words : List String := paragraph1 ++ paragraph2
abbrev firstView (loss contact : Nat) := contact ≤ loss
abbrev secondView (loss contact : Nat) := contact < loss

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 2).take 3 = ["רמי", "בר", "חמא"]) else
  if p = «rav-chisda» then decide ((words.drop 5).take 2 = ["מרב", "חסדא"]) else
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 13).take 5 = ["רב", "הונא", "בריה", "דרב", "יהושע"]) else
  if p = «abaye» then decide ((words.drop 51).take 1 = ["אביי"]) else
  false

theorem textualCase (l c : Nat) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 22).take 5 = ["היתה", "לה", "שעת", "הכושר", "ונפסלה"] ∧
     (words.drop 32).take 3 = ["בזה", "אחר", "זה"] ∧
     (words.drop 36).take 2 = ["בבת", "אחת"]) ∧
    ((firstView l c ∧ ¬ secondView l c) ↔ c = l) := by
  refine ⟨by decide, ?_⟩
  unfold firstView secondView
  omega

theorem consequence (l c : Nat) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 7).take 4 = ["ניתז", "על", "בגד", "טמא"] ∧
     (words.drop 35).take 4 = ["אבל", "בבת", "אחת", "לא"] ∧
     (words.drop 39).take 4 = ["או", "דלמא", "לא", "שנא"]) ∧
    ((firstView l c ∧ ¬ firstView l (c+1) ∧ ¬ secondView l c ∧ ¬ secondView l (c+1)) ↔ l = c) := by
  refine ⟨by decide, ?_⟩
  unfold firstView secondView
  omega

end Talmud.RamiAndTheTimingOfDisqualification
