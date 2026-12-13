import VerifiedTalmud.Catalog

namespace Talmud.ServiceAsOne
open Catalog

/- SOURCE: Avodah Zarah 24a:18.
MODELING: Yosef’s weaker possibility versus Abaye’s use of the clause about common service. Treat its connection to conversion as an additional interpretive premise. -/

def weak (p : Person) (withdraw : Prop) (converted : Prop) := p=«rav-yosef-b-chiyya» ∧ withdraw ∧ ¬converted

def answer (p : Person) (serve : Prop) := p=abaye ∧ serve

def bridge (serve : Prop) (converted : Prop) := serve → converted

theorem rejectAlternative (withdraw : Prop) (serve : Prop) (converted : Prop) : answer abaye serve → bridge serve converted → ¬weak «rav-yosef-b-chiyya» withdraw converted := by
  unfold weak answer bridge at *
  grind

theorem interpretiveHinge (withdraw : Prop) (serve : Prop) (converted : Prop) : weak «rav-yosef-b-chiyya» withdraw converted → answer abaye serve → ¬bridge serve converted := by
  unfold weak answer bridge at *
  grind

end Talmud.ServiceAsOne
