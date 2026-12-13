import VerifiedTalmud.Catalog

namespace Talmud.AgreementOrPreference
open Catalog

/- SOURCE: Berakhot 33b:10–12.
MODELING: Contrast Rabbi Yohanan's agreement report with Rabbi Hiyya bar Abba's more modest preference. Model agreement as preference plus absence of opposition, leaving opposition unsettled by preference alone. -/

def agreement (p : Person) (preferred : Prop) (unanimous : Prop) := p=«rabbi-yochanan-b-napacha» ∧ unanimous ∧ preferred

def appearance (p : Person) (preferred : Prop) := p=«rabbi-chiyya-b-abba» ∧ preferred

def account (unanimous : Prop) (opposition : Prop) := unanimous ↔ ¬opposition

theorem discriminatingEvidence (preferred : Prop) (unanimous : Prop) (opposition : Prop) : account unanimous opposition → appearance «rabbi-chiyya-b-abba» preferred → (¬agreement «rabbi-yochanan-b-napacha» preferred unanimous ↔ opposition) := by
  unfold agreement appearance account at *
  grind

theorem strongerConclusion (preferred : Prop) (unanimous : Prop) (opposition : Prop) : account unanimous opposition → (agreement «rabbi-yochanan-b-napacha» preferred unanimous ↔ appearance «rabbi-chiyya-b-abba» preferred ∧ ¬opposition) ∧ (appearance «rabbi-chiyya-b-abba» True ∧ ¬agreement «rabbi-yochanan-b-napacha» True False) := by
  unfold agreement appearance account at *
  grind

end Talmud.AgreementOrPreference
