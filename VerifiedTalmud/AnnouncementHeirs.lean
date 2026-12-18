import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.AnnouncementHeirs
open Catalog
set_option autoImplicit false

def announce (d c : Prop) := (¬d ∨ c)

def attribution13 : List String := ["ותנא", "קמא", "זמנין", "דנפיק", "מיניה", "זרעא", "מעליא", "ואכיל", "ליה", "שנאמר", "(איוב", "כז,", "יז)", "יכין", "וצדיק", "ילבש:"]

def participant (p : Person) : Bool :=
  if p = «book-of-job» then decide ((attribution13.drop 10).take 3 = ["(איוב", "כז,", "יז)"]) else
  false

theorem heir (d c : Prop) : (participant «book-of-job» = true) ∧
    ((announce d c ∧ ¬announce d False) ↔ d ∧ c) := by
  refine ⟨by decide, ?_⟩
  unfold announce at *
  grind

theorem uncertainty (d c : Prop) (h : d) : (participant «book-of-job» = true) ∧
    (¬(announce d c ↔ announce d (¬c))) := by
  refine ⟨by decide, ?_⟩
  unfold announce at *
  grind

end Talmud.AnnouncementHeirs
