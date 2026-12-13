import VerifiedTalmud.Catalog

namespace Talmud.MortarTransfer
open Catalog

/- SOURCE: Jerusalem Talmud Bava Batra 4:3:1–2.
MODELING: Anonymous house-sale teaching and qualification. Treat a hewn mortar as fixed and distinguish one merely affixed. The explicit all-contents clause overrides the default in both readings. -/

def broad (allItems hewn fixed : Prop) := allItems ∨ hewn ∨ fixed
def narrow (allItems hewn : Prop) := allItems ∨ hewn

theorem gap (a h f : Prop) : broad a h f ∧ ¬narrow a h ↔ f ∧ ¬h ∧ ¬a := by
  unfold broad narrow at *
  grind

theorem outside (a h f : Prop) : ¬broad a h f ∧ ¬narrow a h ↔ ¬a ∧ ¬h ∧ ¬f := by
  unfold broad narrow at *
  grind

end Talmud.MortarTransfer
