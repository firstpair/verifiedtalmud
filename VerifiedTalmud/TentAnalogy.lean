import VerifiedTalmud.Catalog

namespace Talmud.TentAnalogy
open Catalog

/- SOURCE: Avodah Zarah 32b:6.
MODELING: Judah ben Beteira’s tent analogy, without choosing between namesakes. Isolate the stated transmission from a hypothetical contact requirement. -/

def transmit (offering : Prop) (shared : Prop) (impure : Prop) := offering → shared → impure

def contact (touch : Prop) (impure : Prop) := impure → touch

theorem indirectTransmission (offering : Prop) (shared : Prop) (touch : Prop) (impure : Prop) : transmit offering shared impure → contact touch impure → offering → shared → touch := by
  unfold transmit contact at *
  grind

theorem distinguishingCase (offering : Prop) (shared : Prop) (touch : Prop) (impure : Prop) : offering → shared → ¬touch → (transmit offering shared impure ↔ ¬contact touch impure) := by
  unfold transmit contact at *
  grind

end Talmud.TentAnalogy
