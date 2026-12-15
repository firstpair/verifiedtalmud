import VerifiedTalmud.Catalog
/-! 43a:1. Rav’s; the student said Rav is dead and the halakhot of Grace after Meals were not yet learned. Anyone the model marks as the one mourned is Rav. Once they said “let us go and eat in such a place”, it is as if they reclined together; the flags mark that statement and actually sitting together. -/
namespace Talmud.RavIsDeadAndGraceAfterMeals
open Catalog

def words : List String := ["אהדר", "קרעיה", "לאחוריה", "וקרע", "קריעה", "אחרינא", "אמר", "נח", "נפשיה", "דרב", "וברכת", "מזונא", "לא", "גמרינן", "עד", "דאתא", "ההוא", "סבא", "רמא", "להו", "מתניתין", "אברייתא", "ושני", "להו", "כיון", "דאמרי", "ניזיל", "וניכול", "לחמא", "בדוך", "פלן", "כהסבו", "דמי:"]

abbrev asIfReclined (saidLetUsEat : Bool) (sitting : Bool) : Bool := saidLetUsEat || sitting
abbrev mourned (p : Person) : Bool := decide (p = «rav»)

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 9).take 1 = ["דרב"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     (words.drop 7).take 3 = ["נח", "נפשיה", "דרב"]) ∧
    (∀ p : Person, mourned p = true → p = «rav») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

theorem consequence (s : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 24).take 9 = ["כיון", "דאמרי", "ניזיל", "וניכול", "לחמא", "בדוך", "פלן", "כהסבו", "דמי:"]) ∧
    (asIfReclined true s = true ∧ asIfReclined false false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.RavIsDeadAndGraceAfterMeals
