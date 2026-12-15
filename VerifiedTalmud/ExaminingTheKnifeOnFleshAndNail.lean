import VerifiedTalmud.Catalog
/-! 17b:9. The first flag says the view is Rav Pappa’s, the second that the knife was passed over flesh, the third that it was passed over a fingernail. In Sura the flesh that the knife cuts is what tests it. Examination on the flesh and on the fingernail, both. -/
namespace Talmud.ExaminingTheKnifeOnFleshAndNail
open Catalog

def words : List String := ["בסורא", "אמרי", "בישרא", "אכלה", "בישרא", "לבדקה", "אמר", "רב", "פפא", "צריכא", "בדיקה", "אבישרא", "ואטופרא", "(ואתלתא", "רוחתא)"]

abbrev validCheck (pappa flesh nail : Bool) : Bool := flesh && (!pappa || nail)

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 6).take 3 = ["אמר", "רב", "פפא"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 2).take 4 = ["בישרא", "אכלה", "בישרא", "לבדקה"]) ∧
    (validCheck false true n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (f n : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 9).take 4 = ["צריכא", "בדיקה", "אבישרא", "ואטופרא"]) ∧
    (validCheck true f n = (f && n)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases n <;> decide

end Talmud.ExaminingTheKnifeOnFleshAndNail
