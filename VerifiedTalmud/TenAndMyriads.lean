import VerifiedTalmud.Catalog

namespace Talmud.TenAndMyriads
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 7:3:5.
MODELING: Use form identifiers for the recitation. Reading אחד עשר as in English, the sages identify the form for ten with that for ten myriads. רבא follows the English naming Rava. The hundred form is tested separately. -/

def practice (p : Person) (tenForm : Nat) (myriadForm : Nat) := p=rava ∧ tenForm=myriadForm

theorem transferTest (tenForm : Nat) (hundredForm : Nat) (myriadForm : Nat) : practice rava tenForm myriadForm → (hundredForm≠tenForm ↔ hundredForm≠myriadForm) := by
  unfold practice at *
  grind

theorem intermediateConstraint (tenForm : Nat) (hundredForm : Nat) (myriadForm : Nat) : practice rava tenForm myriadForm → tenForm≤hundredForm → hundredForm≤myriadForm → hundredForm=tenForm := by
  unfold practice at *
  grind

end Talmud.TenAndMyriads
