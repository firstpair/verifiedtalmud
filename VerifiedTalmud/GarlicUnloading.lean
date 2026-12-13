import VerifiedTalmud.Catalog

namespace Talmud.GarlicUnloading
open Catalog
set_option autoImplicit false

def exampleCase (p : Person) (u g b : Prop) := p=«mar-b-rav-ashi» ∧ ((g → u ∧ ¬b))

theorem blockProof (u g b : Prop) (x : exampleCase «mar-b-rav-ashi» u g b) (a : g) : u ∧ ¬(u → b) := by
  unfold exampleCase at *
  grind

theorem limit : exampleCase «mar-b-rav-ashi» True False True ∧ exampleCase «mar-b-rav-ashi» True False False := by
  unfold exampleCase at *
  grind

end Talmud.GarlicUnloading
