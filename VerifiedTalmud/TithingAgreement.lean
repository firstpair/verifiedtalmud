import VerifiedTalmud.Catalog

namespace Talmud.TithingAgreement
open Catalog

/- SOURCE: Jerusalem Talmud Demai 3:4:9.
MODELING: Yohanan reports Shimon’s practical concession. Compare with the parallel requirement under the Sages assuming a choice between the two. -/

def concession (p : Person) (followsShimon : Prop) (separate : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (followsShimon → separate)

def sages (followsShimon : Prop) (separate : Prop) := ¬followsShimon → separate

theorem practiceInvariant (followsShimon : Prop) (separate : Prop) : concession «rabbi-yochanan-b-napacha» followsShimon separate → sages followsShimon separate → separate := by
  unfold concession sages at *
  grind

theorem noPartyIdentification (separate : Prop) : separate → concession «rabbi-yochanan-b-napacha» True separate ∧ concession «rabbi-yochanan-b-napacha» False separate := by
  unfold concession at *
  grind

end Talmud.TithingAgreement
