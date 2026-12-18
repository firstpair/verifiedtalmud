import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.CorrectingOneLetter
open Catalog

/- SOURCE: Menachot 30a:10.
MODELING: Chain Rav Sheshet's writing credit for correction with Rav's Sinai comparison conditionally on treating credited writing like original writing for the comparison. -/

def correction (p : Person) (corrections : Nat) (credited : Prop) := p=«rav-sheshet» ∧ (0<corrections → credited)

def analogy (p : Person) (wrote : Prop) (sinai : Prop) := p=rav ∧ (wrote → sinai)

def bridge (wrote : Prop) (credited : Prop) := credited → wrote

def attribution10 : List String := ["וא\"ר", "יהושע", "בר", "אבא", "אמר", "רב", "גידל", "אמר", "רב", "הלוקח", "ס\"ת", "מן", "השוק", "כחוטף", "מצוה", "מן", "השוק", "כתבו", "מעלה", "עליו", "הכתוב", "כאילו", "קיבלו", "מהר", "סיני", "אמר", "רב", "ששת", "אם", "הגיה", "אפי'", "אות", "אחת", "מעלה", "עליו", "כאילו", "כתבו"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-abba» then decide ((attribution10.drop 0).take 4 = ["וא\"ר", "יהושע", "בר", "אבא"]) else
  if p = «rav-giddel» then decide ((attribution10.drop 5).take 2 = ["רב", "גידל"]) else
  false

theorem transitiveComparison (corrections : Nat) (wrote : Prop) (credited : Prop) (sinai : Prop) : (participant «rabbi-yehoshua-b-abba» = true ∧
     participant «rav-giddel» = true) ∧
    (correction «rav-sheshet» corrections credited → analogy «rav» wrote sinai → bridge wrote credited → 0<corrections → sinai) := by
  refine ⟨by decide, ?_⟩
  unfold correction analogy bridge at *
  grind

theorem identifyingTheGap (corrections : Nat) (wrote : Prop) (credited : Prop) (sinai : Prop) : (participant «rabbi-yehoshua-b-abba» = true ∧
     participant «rav-giddel» = true) ∧
    (correction «rav-sheshet» corrections credited → analogy «rav» wrote sinai → 0<corrections → ¬sinai → credited ∧ ¬wrote ∧ ¬bridge wrote credited) := by
  refine ⟨by decide, ?_⟩
  unfold correction analogy bridge at *
  grind

end Talmud.CorrectingOneLetter
