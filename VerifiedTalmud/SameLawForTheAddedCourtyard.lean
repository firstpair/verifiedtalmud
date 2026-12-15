import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 14b:18. The flags mark entry into the original court and into a properly consecrated addition. Rav Shimi bar Ḥiyya: “according to all that I show you” makes the addition like the original. Same flags. Only one who entered neither the original nor an added court is exempt. -/
namespace Talmud.SameLawForTheAddedCourtyard
open Catalog

def words : List String := ["אחד", "הנכנס", "לעזרה", "וכו':", "מנא", "הני", "מילי", "אמר", "רב", "שימי", "בר", "חייא", "דאמר", "קרא", "(שמות", "כה,", "ט)", "ככל", "אשר", "אני", "מראה", "אותך", "את", "תבנית", "המשכן", "ואת", "תבנית", "כל", "כליו"]

abbrev liableOnEntry (originalCourt addedCourt : Bool) : Bool := originalCourt || addedCourt

def inPassage (p : Person) : Bool :=
  if p = «rav-shimi-b-hiyya» then decide ((words.drop 9).take 3 = ["שימי", "בר", "חייא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-shimi-b-hiyya» = true ∧
     (words.drop 17).take 5 = ["ככל", "אשר", "אני", "מראה", "אותך"]) ∧
    (liableOnEntry false a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (o a : Bool) :
    (inPassage «rav-shimi-b-hiyya» = true ∧
     (words.drop 25).take 4 = ["ואת", "תבנית", "כל", "כליו"]) ∧
    (liableOnEntry o a = false → o = false ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases a <;> decide

end Talmud.SameLawForTheAddedCourtyard
