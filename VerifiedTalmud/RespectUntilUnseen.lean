import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.RespectUntilUnseen
open Catalog

/- SOURCE: Yoma 53a:24–25.
MODELING: Track Rabbi Elazar's response while still in sight in each of two separate departure scenarios. No constraints after visibility ends. -/

def conduct (p : Person) (start : Nat) (hidden : Nat) (now : Nat) (teacherLeaves : Prop) (stays : Prop) (backs : Prop) := p=«rabbi-elazar-b-pedat» ∧ (start≤now ∧ now<hidden → (teacherLeaves → stays) ∧ (¬teacherLeaves → backs))

def attribution24 : List String := ["וכן", "תלמיד", "הנפטר", "מרבו", "לא", "יחזיר", "פניו", "וילך", "אלא", "מצדד", "פניו", "והולך", "כי", "הא", "דר'", "אלעזר", "כד", "הוה", "מיפטר", "מיניה", "דר'", "יוחנן", "כד", "הוה", "בעי", "ר'", "יוחנן", "לסגויי", "הוה", "גחין", "קאי", "ר'", "אלעזר", "אדוכתיה", "עד", "דהוה", "מיכסי", "ר'", "יוחנן", "מיניה"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution24.drop 20).take 2 = ["דר'", "יוחנן"]) else
  false

theorem absentResponses (start : Nat) (hidden : Nat) (now : Nat) (teacherLeaves : Prop) (stays : Prop) (backs : Prop) : (participant «rabbi-yochanan-b-napacha» = true) ∧
    (conduct «rabbi-elazar-b-pedat» start hidden now teacherLeaves stays backs → start≤now → ¬stays → ¬backs → hidden≤now) := by
  refine ⟨by decide, ?_⟩
  unfold conduct at *
  grind

theorem identifyingTheMover (start : Nat) (hidden : Nat) (now : Nat) (teacherLeaves : Prop) (stays : Prop) (backs : Prop) : (participant «rabbi-yochanan-b-napacha» = true) ∧
    (conduct «rabbi-elazar-b-pedat» start hidden now teacherLeaves stays backs → start≤now → now<hidden → ¬(stays ∧ backs) → (teacherLeaves ↔ stays)) := by
  refine ⟨by decide, ?_⟩
  unfold conduct at *
  grind

end Talmud.RespectUntilUnseen
