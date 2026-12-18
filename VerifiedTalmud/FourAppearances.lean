import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.FourAppearances
open Catalog

/- SOURCE: Niddah 21a:9.
MODELING: For the isolated tissue case use Samuel’s four-type limitation on Judah. Compare an unrestricted reading. -/

def limited (p : Person) (listed : Prop) (impure : Prop) := p=«shmuel-(amora)» ∧ (impure ↔ listed)

def blanket (impure : Prop) := impure

def attribution9 : List String := ["גמ׳", "אמר", "רב", "יהודה", "אמר", "שמואל", "לא", "טימא", "רבי", "יהודה", "אלא", "בחתיכה", "של", "ארבעת", "מיני", "דמים", "אבל", "של", "שאר", "מיני", "דמים", "טהורה"]

def participant (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution9.drop 2).take 2 = ["רב", "יהודה"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((attribution9.drop 8).take 2 = ["רבי", "יהודה"]) else
  false

theorem decisiveClassification (listed : Prop) (impure : Prop) : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rabbi-yehudah-b-ilai» = true) ∧
    (limited «shmuel-(amora)» listed impure → (¬blanket impure ↔ ¬listed)) := by
  refine ⟨by decide, ?_⟩
  unfold limited blanket at *
  grind

theorem rivalOutcomes (listed : Prop) (impure : Prop) : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rabbi-yehudah-b-ilai» = true) ∧
    (¬listed → (limited «shmuel-(amora)» listed impure ↔ ¬blanket impure)) := by
  refine ⟨by decide, ?_⟩
  unfold limited blanket at *
  grind

end Talmud.FourAppearances
