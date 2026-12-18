import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.PrayerAuthor
open Catalog

/- SOURCE: Berakhot 29a:2–4.
MODELING: Rav’s rule for a mistaken prayer leader and the proposed exception for the author. Model the initial answer before further objections. -/

def usual (p : Person) (special : Prop) (remove : Prop) := p=rav ∧ (remove ↔ special)

def revised (special : Prop) (author : Prop) (remove : Prop) := remove ↔ special ∧ ¬author

def attribution2 : List String := ["אמאי", "לא", "העלוהו", "והאמר", "רב", "יהודה", "אמר", "רב", "טעה", "בכל", "הברכות", "כלן", "אין", "מעלין", "אותו", "בברכת", "הצדוקים", "מעלין", "אותו", "חיישינן", "שמא", "מין", "הוא"]
def attribution3 : List String := ["שאני", "שמואל", "הקטן", "דאיהו", "תקנה"]
def attribution4 : List String := ["וניחוש", "דלמא", "הדר", "ביה", "אמר", "אביי", "גמירי", "טבא", "לא", "הוי", "בישא"]

def participant (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution2.drop 4).take 2 = ["רב", "יהודה"]) else
  if p = «shmuel-the-little» then decide ((attribution3.drop 1).take 2 = ["שמואל", "הקטן"]) else
  if p = «abaye» then decide ((attribution4.drop 5).take 1 = ["אביי"]) else
  false

theorem pointOfTension (special : Prop) (author : Prop) (remove : Prop) : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «shmuel-the-little» = true ∧
     participant «abaye» = true) ∧
    (¬(usual rav special remove ↔ revised special author remove) ↔ special ∧ author) := by
  refine ⟨by decide, ?_⟩
  unfold usual revised at *
  grind

theorem inferenceFromRetention (special : Prop) (author : Prop) (remove : Prop) : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «shmuel-the-little» = true ∧
     participant «abaye» = true) ∧
    (special → revised special author remove → ¬remove → author ∧ ¬usual rav special remove) := by
  refine ⟨by decide, ?_⟩
  unfold usual revised at *
  grind

end Talmud.PrayerAuthor
