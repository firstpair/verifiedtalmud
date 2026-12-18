import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 54a:17–18. The flags record cherubim on the ark and figures on the walls. With no ark, only the wall figures remain. Count the two verses about the wall carvings and the one about the attachment. -/
namespace Talmud.PaintedCherubimSecondTemple
open Catalog

def paragraph17 : List String := ["רב", "אחא", "בר", "יעקב", "אמר", "לעולם", "במקדש", "שני", "וכרובים", "דצורתא", "הוו", "קיימי", "דכתיב", "(מלכים", "א", "ו,", "כט)", "ואת", "כל", "קירות", "הבית", "מסב", "קלע", "(מלכים", "א", "ו,", "לה)", "כרובים", "ותמרות", "ופטורי", "ציצים", "וצפה", "זהב", "מישר", "על", "המחוקה"]
def paragraph18 : List String := ["וכתיב", "(מלכים", "א", "ז,", "לו)", "כמער", "איש", "ולויות", "מאי", "כמער", "איש", "ולויות", "אמר", "רבה", "בר", "רב", "שילא"]

def words : List String := paragraph17 ++ paragraph18
abbrev shown (ark painted : Bool) := ark || painted

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-yaakov» then decide ((words.drop 1).take 3 = ["אחא", "בר", "יעקב"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabba-bar-sheila» then decide ((paragraph18.drop 13).take 4 = ["רבה", "בר", "רב", "שילא"]) else
  false

theorem textualCase (p : Bool) :
    (participant «rabba-bar-sheila» = true) ∧
    ((inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 5).take 7 = ["לעולם", "במקדש", "שני", "וכרובים", "דצורתא", "הוו", "קיימי"]) ∧
    (shown false p = true ↔ p = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (a b : Nat) :
    (participant «rabba-bar-sheila» = true) ∧
    ((inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 41).take 3 = ["כמער", "איש", "ולויות"]) ∧
    (a = 2 → b = 1 → a + b = 3)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

end Talmud.PaintedCherubimSecondTemple
