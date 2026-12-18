import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.SaltRestriction
open Catalog
set_option autoImplicit false

def bar (p : Person) (r d s : Prop) := p=«mar-b-rav-ashi» ∧ (r ∧ (d ∨ s))

def attribution10 : List String := ["תני", "רב", "כהנא", "בריה", "דרב", "חיננא", "סבא", "פת", "שאפאה", "עם", "צלי", "בתנור", "אסור", "לאכלה", "בכותחא", "ההיא", "ביניתא", "דאיטווא", "בהדי", "בישרא", "אסרה", "רבא", "מפרזיקיא", "למיכליה", "בכותחא", "מר", "בר", "רב", "אשי", "אמר", "אפי'", "במילחא", "נמי", "אסורה", "משום", "דקשיא", "לריחא", "ולדבר", "אחר:"]

def participant (p : Person) : Bool :=
  if p = «rav-kahana-b-rav-hinena-sava» then decide ((attribution10.drop 1).take 6 = ["רב", "כהנא", "בריה", "דרב", "חיננא", "סבא"]) else
  if p = «rava-of-parzika» then decide ((attribution10.drop 21).take 2 = ["רבא", "מפרזיקיא"]) else
  false

theorem salt (r d s : Prop) : (participant «rav-kahana-b-rav-hinena-sava» = true ∧
     participant «rava-of-parzika» = true) ∧
    ((bar «mar-b-rav-ashi» r d s ∧ ¬(r ∧ d)) ↔ r ∧ s ∧ ¬d) := by
  refine ⟨by decide, ?_⟩
  unfold bar at *
  grind

theorem switch (r d s : Prop) (x : d ∨ s) : (participant «rav-kahana-b-rav-hinena-sava» = true ∧
     participant «rava-of-parzika» = true) ∧
    (bar «mar-b-rav-ashi» r d s ∧ bar «mar-b-rav-ashi» r s d ↔ r) := by
  refine ⟨by decide, ?_⟩
  unfold bar at *
  grind

end Talmud.SaltRestriction
