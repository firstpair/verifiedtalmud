import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! Shevuot 30b:2,9–11. MODEL: distinguish declining to attend
from sitting once present. Limit the override to the reported case
of honor and the exception to the two areas contrasted in the text. -/
namespace Talmud.WitnessHonor
open Catalog

def baseline (p : Person) (witness sit : Prop) :=
  p = «ulla» ∧ (witness → ¬ sit)
def actual (p : Person) (honor sit : Prop) :=
  p = «amemar» ∧ (sit ↔ honor)
def caseOf (w client : Person) (honor sit : Prop) :=
  w = «rav-yeimar» ∧ client = «mar-zutra» ∧ honor ∧ sit

def attribution11 : List String := ["רב", "יימר", "הוה", "ידע", "ליה", "סהדותא", "למר", "זוטרא", "אתא", "לקמיה", "דאמימר", "אותבינהו", "לכולהו", "אמר", "ליה", "רב", "אשי", "לאמימר", "והאמר", "עולא", "מחלוקת", "בבעלי", "דינין", "אבל", "בעדים", "דברי", "הכל", "בעמידה", "א\"ל", "האי", "עשה", "והאי", "עשה", "עשה", "דכבוד", "תורה", "עדיף"]

def participant (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((attribution11.drop 13).take 4 = ["אמר", "ליה", "רב", "אשי"]) else
  false

theorem conflict (h s : Prop) (a : caseOf «rav-yeimar» «mar-zutra» h s) :
    (participant «rav-ashi» = true) ∧
    (¬ baseline «ulla» True s ∧ actual «amemar» h s) := by
  refine ⟨by decide, ?_⟩
  simp [caseOf] at a; simp [baseline,actual,a]

theorem priority (h s : Prop) (a : actual «amemar» h s) :
    (participant «rav-ashi» = true) ∧
    (baseline «ulla» True s ↔ ¬ h) := by
  refine ⟨by decide, ?_⟩
  simp [actual] at a; simp [baseline,a]

theorem compatible (h : Prop) :
    (participant «rav-ashi» = true) ∧
    ((∃ s, baseline «ulla» True s ∧ actual «amemar» h s) ↔ ¬ h) := by
  refine ⟨by decide, ?_⟩
  constructor
  · rintro ⟨s,k,a⟩; exact (priority h s a).2.mp k
  · intro n; exact ⟨False,by simp [baseline],by simp [actual,n]⟩

def excuse (p : Person) (monetary lower demeaning : Prop) :=
  p = «rabbah-b-rav-huna» ∧ monetary ∧ lower ∧ demeaning
def analogous (p : Person) (demeaning : Prop) := p = «rav-shesha-b-rav-idi» ∧ demeaning

theorem comparison (d : Prop) :
    excuse «rabbah-b-rav-huna» True True d ↔ analogous «rav-shesha-b-rav-idi» d := by
  simp [excuse,analogous]

theorem restriction (money lower d : Prop) :
    (analogous «rav-shesha-b-rav-idi» d ∧ ¬ excuse «rabbah-b-rav-huna» money lower d) ↔ d ∧ (¬ money ∨ ¬ lower) := by
  simp [excuse,analogous]; grind

theorem change_of_case (lower d : Prop) :
    (excuse «rabbah-b-rav-huna» True lower d ∧ ¬ excuse «rabbah-b-rav-huna» False lower d) ↔ lower ∧ d := by
  simp [excuse]

theorem distinct (money lower d : Prop) :
    (participant «rav-ashi» = true) ∧
    ((∃ h s, caseOf «rav-yeimar» «mar-zutra» h s ∧ actual «amemar» h s ∧ ¬ excuse «rabbah-b-rav-huna» money lower d) ↔
    ¬ (money ∧ lower ∧ d)) := by
  refine ⟨by decide, ?_⟩
  constructor
  · rintro ⟨_,_,_,_,k⟩; simpa [excuse] using k
  · intro h
    exact ⟨True,True,by simp [caseOf],by simp [actual],by simpa [excuse] using h⟩

end Talmud.WitnessHonor
