import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.JosephJudah
open Catalog

/- SOURCE: Sotah 36b:10.
MODELING: Contrast one added divine letter for Joseph with full representation in Judah, using the English four-letter gloss. Counts are not lengths of the names. -/

def privateCase (p : Person) (added : Nat) := p=«joseph» ∧ added=1

def publicCase (p : Person) (represented : Nat) (divine : Nat) := p=«judah» ∧ represented=divine

def attribution10 : List String := ["אמר", "רב", "חנא", "בר", "ביזנא", "א\"ר", "שמעון", "חסידא", "יוסף", "שקידש", "שם", "שמים", "בסתר", "הוסיפו", "עליו", "אות", "אחת", "משמו", "של", "הקב\"ה", "יהודה", "שקידש", "שם", "שמים", "בפרהסיא", "נקרא", "כולו", "על", "שמו", "של", "הקב\"ה"]

def participant (p : Person) : Bool :=
  if p = «rabbi-chana-b-bizna» then decide ((attribution10.drop 1).take 4 = ["רב", "חנא", "בר", "ביזנא"]) else
  if p = «rabbi-shimon-hasida» then decide ((attribution10.drop 5).take 3 = ["א\"ר", "שמעון", "חסידא"]) else
  false

theorem generalContrast (added : Nat) (represented : Nat) (divine : Nat) : (participant «rabbi-chana-b-bizna» = true ∧
     participant «rabbi-shimon-hasida» = true) ∧
    (privateCase «joseph» added → publicCase «judah» represented divine → divine>1 → added<represented) := by
  refine ⟨by decide, ?_⟩
  unfold privateCase publicCase at *
  grind

theorem fourLetterReading (added : Nat) (represented : Nat) (divine : Nat) : (participant «rabbi-chana-b-bizna» = true ∧
     participant «rabbi-shimon-hasida» = true) ∧
    (privateCase «joseph» added → publicCase «judah» represented divine → divine=4 → represented-added=3) := by
  refine ⟨by decide, ?_⟩
  unfold privateCase publicCase at *
  grind

end Talmud.JosephJudah
