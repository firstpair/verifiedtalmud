import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 75a:2–3. The flags mark roasting on a grill and a grill that is perforated. This follows the emended reading of the Mishnah given here. Rav Ḥinena bar Idi asks about an oven heated with peels of orlah and then swept. The answer permits the bread even for the one who forbids in the unswept case. -/
namespace Talmud.PerforatedGrillAndSweptOven
open Catalog

def paragraph2 : List String := ["אין", "צולין", "את", "הפסח", "וכו':", "מעשה", "לסתור", "חסורי", "מיחסרא", "והכי", "קתני", "ואם", "אסכלא", "מנוקבת", "מותר", "ואמר", "רבי", "צדוק", "מעשה", "בר\"ג", "שאמר", "לטבי", "עבדו", "צא", "וצלה", "לנו", "את", "הפסח", "על", "האסכלא", "מנוקבת"]
def paragraph3 : List String := ["בעא", "מיניה", "רב", "חיננא", "בר", "אידי", "מרב", "אדא", "בר", "אהבה", "תנור", "שהסיקו", "בקליפי", "ערלה", "וגרפו", "ואפה", "בו", "את", "הפת", "לדברי", "האוסר", "מהו", "א\"ל", "הפת", "מותרת"]

def words : List String := paragraph2 ++ paragraph3
abbrev allowed (grill perforated : Bool) := !grill || perforated
abbrev breadForbidden (heatedWithOrlah swept : Bool) := heatedWithOrlah && !swept

def inPassage (p : Person) : Bool :=
  if p = «rav-hinena-b-idi» then decide ((words.drop 34).take 3 = ["חיננא", "בר", "אידי"]) else
  false


def participant (p : Person) : Bool :=
  if p = «tavi» then decide ((paragraph2.drop 21).take 2 = ["לטבי", "עבדו"]) else
  if p = «rav-adda-bar-ahava-unspecified» then decide ((paragraph3.drop 6).take 4 = ["מרב", "אדא", "בר", "אהבה"]) else
  false

theorem textualCase (p : Bool) :
    (participant «tavi» = true ∧
     participant «rav-adda-bar-ahava-unspecified» = true) ∧
    ((inPassage «rav-hinena-b-idi» = true ∧
     (words.drop 11).take 4 = ["ואם", "אסכלא", "מנוקבת", "מותר"]) ∧
    (allowed true p = true ↔ p = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (h : Bool) :
    (participant «tavi» = true ∧
     participant «rav-adda-bar-ahava-unspecified» = true) ∧
    ((inPassage «rav-hinena-b-idi» = true ∧
     (words.drop 41).take 9 = ["תנור", "שהסיקו", "בקליפי", "ערלה", "וגרפו", "ואפה", "בו", "את", "הפת"] ∧
     (words.drop 54).take 2 = ["הפת", "מותרת"]) ∧
    (breadForbidden h true = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.PerforatedGrillAndSweptOven
