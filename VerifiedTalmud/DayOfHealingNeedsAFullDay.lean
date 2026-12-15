import VerifiedTalmud.Catalog
/-! 71b:3–4. The first flag says the circumcision follows a recovery, the second that a full twenty-four hours have passed. From birth no full day is needed; from recovery it is. The first flag says the baby’s eye hurt, the second that he recovered before the slaughter. Rav Pappa: the eye hurt and healed in between, so he was not fit at the slaughter. -/
namespace Talmud.DayOfHealingNeedsAFullDay
open Catalog

def paragraph3 : List String := ["לא", "עדיף", "יום", "הבראתו", "מיום", "הולדו", "דאילו", "יום", "הולדו", "לא", "בעינן", "מעת", "לעת", "ואילו", "יום", "הבראתו", "בעינן", "מעת", "לעת"]
def paragraph4 : List String := ["רב", "פפא", "אמר", "כגון", "דכאיב", "ליה", "עיניה", "לינוקא", "ואיתפח", "ביני", "וביני"]

def words : List String := paragraph3 ++ paragraph4
abbrev mayCircumcise (afterHealing fullDayPassed : Bool) : Bool := !afterHealing || fullDayPassed
abbrev absentAtSlaughter (eyeSick recoveredBefore : Bool) : Bool := eyeSick && !recoveredBefore

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 19).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 13).take 6 = ["ואילו", "יום", "הבראתו", "בעינן", "מעת", "לעת"]) ∧
    (mayCircumcise true f = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (r : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 22).take 5 = ["כגון", "דכאיב", "ליה", "עיניה", "לינוקא"]) ∧
    (absentAtSlaughter true r = !r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.DayOfHealingNeedsAFullDay
