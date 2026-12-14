import VerifiedTalmud.Catalog
/-! 70a:7. The flags record a marriage and a wife unsuited to him in lineage. Count plowing and sowing with salt once each. -/
namespace Talmud.UnfitMarriagePlowAndSalt
open Catalog

def words : List String := ["אמר", "רבה", "בר", "בר", "חנה", "כל", "הנושא", "אשה", "שאינה", "הוגנת", "לו", "מעלה", "עליו", "הכתוב", "כאילו", "חרשו", "לכל", "העולם", "כולו", "וזרעו", "מלח", "שנאמר", "(נחמיה", "ז,", "סא)", "ואלה", "העולים", "מתל", "מלח", "תל", "חרשא"]

abbrev censured (married unfit : Bool) := married && unfit

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 1).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  false

theorem textualCase (m u : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 5).take 6 = ["כל", "הנושא", "אשה", "שאינה", "הוגנת", "לו"]) ∧
    (censured m u = true ↔ m = true ∧ u = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases u <;> decide

theorem consequence (p s : Nat) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 15).take 6 = ["חרשו", "לכל", "העולם", "כולו", "וזרעו", "מלח"]) ∧
    (p = 1 → s = 1 → p + s = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.UnfitMarriagePlowAndSalt
