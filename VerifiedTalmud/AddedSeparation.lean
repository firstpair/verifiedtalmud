import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.AddedSeparation
open Catalog

/- SOURCE: Berakhot 29a:15–17.
MODELING: The objection borrows Akiva’s independent blessing. Count retained blessings plus one distinct addition under the fixed-count reply. No attribution of an abridged rite to Akiva. -/

def inserted (p : Person) (kept : Nat) (total : Nat) := p=Person.akiva ∧ total=kept+1

def attribution15 : List String := ["אמר", "רב", "נחמן", "אמר", "שמואל", "כל", "השנה", "כולה", "מתפלל", "אדם", "הביננו", "חוץ", "ממוצאי", "שבת", "וממוצאי", "ימים", "טובים", "מפני", "שצריך", "לומר", "הבדלה", "בחונן", "הדעת"]
def attribution16 : List String := ["מתקיף", "לה", "רבה", "בר", "שמואל", "ונימרה", "ברכה", "רביעית", "בפני", "עצמה", "מי", "לא", "תנן", "ר\"ע", "אומר", "אומרה", "ברכה", "רביעית", "בפני", "עצמה", "ר'", "אליעזר", "אומר", "בהודאה"]

def participant (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((attribution15.drop 1).take 2 = ["רב", "נחמן"]) else
  if p = «shmuel-(amora)» then decide ((attribution15.drop 3).take 2 = ["אמר", "שמואל"]) else
  if p = «rabbah-bar-shmuel» then decide ((attribution16.drop 2).take 3 = ["רבה", "בר", "שמואל"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((attribution16.drop 20).take 2 = ["ר'", "אליעזר"]) else
  false

theorem replacementNeeded (base : Nat) (kept : Nat) : (participant «rav-nachman-b-yaakov» = true ∧
     participant «shmuel-(amora)» = true ∧
     participant «rabbah-bar-shmuel» = true ∧
     participant «rabbi-eliezer-b-hyrcanus» = true) ∧
    (inserted Person.akiva kept base → kept<base ∧ base-kept=1) := by
  refine ⟨by decide, ?_⟩
  unfold inserted at *
  grind

theorem twoFormats (base : Nat) (total : Nat) : (participant «rav-nachman-b-yaakov» = true ∧
     participant «shmuel-(amora)» = true ∧
     participant «rabbah-bar-shmuel» = true ∧
     participant «rabbi-eliezer-b-hyrcanus» = true) ∧
    (inserted Person.akiva base total → (base=7 ∨ base=18) → (total=8 ∨ total=19) ∧ total≠base) := by
  refine ⟨by decide, ?_⟩
  unfold inserted at *
  grind

end Talmud.AddedSeparation
