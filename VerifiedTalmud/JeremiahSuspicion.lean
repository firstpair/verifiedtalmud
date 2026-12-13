import VerifiedTalmud.Catalog

namespace Talmud.JeremiahSuspicion
open Catalog

/- SOURCE: Bava Kamma 16b:20–22.
MODELING: Model two readings of the accusation, treating the married case as a subclass per the Gemara's reply. For the second verse allow the alternative explanation involving the muddy pit. -/

def broad (p : Person) (generalCase : Prop) := p=«rabbi-elazar-b-pedat» ∧ generalCase

def subclass (generalCase : Prop) (married : Prop) := married → generalCase

def secondVerse (married : Prop) (mud : Prop) := married ∨ mud

theorem sharedExplanation (generalCase : Prop) (married : Prop) (mud : Prop) : subclass generalCase married → married → broad «rabbi-elazar-b-pedat» generalCase ∧ secondVerse married mud := by
  unfold broad subclass secondVerse at *
  grind

theorem priceOfBroaderAccount (generalCase : Prop) (married : Prop) (mud : Prop) : ¬married → (broad «rabbi-elazar-b-pedat» generalCase ∧ secondVerse married mud ↔ generalCase ∧ mud) := by
  unfold broad secondVerse at *
  grind

end Talmud.JeremiahSuspicion
