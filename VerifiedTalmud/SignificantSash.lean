import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.SignificantSash
open Catalog
set_option autoImplicit false

def interposes (p : Person) (a b : Nat) (s : Prop) := p=«rav-chisda» ∧ ((3≤a ∧ 3≤b) ∨ s)

def attribution2 : List String := ["לימא", "פליגא", "דרב", "יהודה", "בריה", "דרבי", "חייא", "שאני", "צלצול", "קטן", "דחשיב"]

def participant (p : Person) : Bool :=
  if p = «yehudah-b-hiyya» then decide ((attribution2.drop 2).take 5 = ["דרב", "יהודה", "בריה", "דרבי", "חייא"]) else
  false

theorem exception (a b : Nat) : (participant «yehudah-b-hiyya» = true) ∧
    ((interposes «rav-chisda» a b True ∧ ¬interposes «rav-chisda» a b False) ↔ a<3 ∨ b<3) := by
  refine ⟨by decide, ?_⟩
  unfold interposes at *
  grind

theorem border (a b : Nat) (h : ¬interposes «rav-chisda» a b False) (k : interposes «rav-chisda» (a+1) (b+1) False) : (participant «yehudah-b-hiyya» = true) ∧
    (a=2 ∨ b=2) := by
  refine ⟨by decide, ?_⟩
  unfold interposes at *
  grind

end Talmud.SignificantSash
