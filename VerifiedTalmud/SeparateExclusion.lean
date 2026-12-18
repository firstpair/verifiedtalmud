import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.SeparateExclusion
open Catalog
set_option autoImplicit false

def needed (p : Person) (eat other : Prop) := p=«rav-pappa» ∧ (¬eat → other)

def attribution9 : List String := ["אמר", "רב", "פפא", "דאמר", "קרא", "(יחזקאל", "מה,", "טו)", "ממשקה", "ישראל", "מן", "המותר", "לישראל", "ואי", "ס\"ד", "אסירי", "להדיוט", "למה", "לי", "קרא", "ממעטינהו", "מגבוה"]

def participant (p : Person) : Bool :=
  if p = «ezekiel» then decide ((attribution9.drop 5).take 1 = ["(יחזקאל"]) else
  false

theorem eliminate (e o : Prop) (a : needed «rav-pappa» e o) (b : ¬o) : (participant «ezekiel» = true) ∧
    (e) := by
  refine ⟨by decide, ?_⟩
  unfold needed at *
  grind

theorem limit (e o : Prop) (b : o) : (participant «ezekiel» = true) ∧
    (needed «rav-pappa» e o ∧ needed «rav-pappa» (¬e) o) := by
  refine ⟨by decide, ?_⟩
  unfold needed at *
  grind

end Talmud.SeparateExclusion
