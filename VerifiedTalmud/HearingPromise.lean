import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.HearingPromise
open Catalog

/- SOURCE: Sanhedrin 8a:4.
MODELING: Nahman bar Isaac distinguishes Moses’ undertaking to hear from a guarantee of existing knowledge. -/

def strong (knows : Prop) (hears : Prop) := hears → knows

def reply (p : Person) (knows : Prop) (learns : Prop) (hears : Prop) := p=«rav-nahman-b-yitzhak» ∧ (hears → knows ∨ learns)

def attribution4 : List String := ["(דברים", "א,", "יז)", "והדבר", "אשר", "יקשה", "מכם", "א\"ר", "חנינא", "ואיתימא", "רבי", "יאשיה", "על", "דבר", "זה", "נענש", "משה", "שנאמר", "(במדבר", "כז,", "ה)", "ויקרב", "משה", "את", "משפטן", "לפני", "ה'", "מתקיף", "לה", "רב", "נחמן", "בר", "יצחק", "מי", "כתיב", "ואשמיעכם", "(דברים", "א,", "יז)", "ושמעתיו", "כתיב", "אי", "גמירנא", "גמירנא", "ואי", "לא", "אזלינא", "וגמירנא"]

def participant (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((attribution4.drop 8).take 2 = ["חנינא", "ואיתימא"]) else
  if p = «rabbi-yoshiah» then decide ((attribution4.drop 10).take 2 = ["רבי", "יאשיה"]) else
  if p = «moses» then decide ((attribution4.drop 15).take 2 = ["נענש", "משה"]) else
  false

theorem actualReferral (knows : Prop) (learns : Prop) (hears : Prop) : (participant «rabbi-chanina-b-chama» = true ∧
     participant «rabbi-yoshiah» = true ∧
     participant «moses» = true) ∧
    (hears → ¬knows → (reply «rav-nahman-b-yitzhak» knows learns hears ∧ ¬strong knows hears ↔ learns)) := by
  refine ⟨by decide, ?_⟩
  unfold strong reply at *
  grind

theorem agreementWithoutLearning (knows : Prop) (learns : Prop) (hears : Prop) : (participant «rabbi-chanina-b-chama» = true ∧
     participant «rabbi-yoshiah» = true ∧
     participant «moses» = true) ∧
    (¬learns → (reply «rav-nahman-b-yitzhak» knows learns hears ↔ strong knows hears)) := by
  refine ⟨by decide, ?_⟩
  unfold strong reply at *
  grind

end Talmud.HearingPromise
