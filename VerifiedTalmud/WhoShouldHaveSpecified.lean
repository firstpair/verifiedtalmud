import VerifiedTalmud.Catalog
/-! 71a:7. Yehuda ben Nekosa’s first explanation before Rabbi is questioned. Hold the owner’s silence constant. For a nonintegral accessory the result still varies with the transfer. A buyer should have requested express inclusion. The recipient of a gift need not make that request. Exclude an express reservation by the giver. -/
namespace Talmud.WhoShouldHaveSpecified
open Catalog

def words : List String := ["האי", "זה", "פירש", "וזה", "לא", "פירש", "זה", "לא", "פירש", "וזה", "לא", "פירש", "הוא", "אלא", "זה", "היה", "לו", "לפרש", "וזה", "לא", "היה", "לו", "לפרש"]
def context71ap6 : List String := ["גמ׳", "מאי", "שנא", "מכר", "ומאי", "שנא", "מתנה", "פירש", "יהודה", "בן", "נקוסא", "לפני", "רבי", "זה", "פירש", "וזה", "לא", "פירש"]
def context71ap4 : List String := ["בד\"א", "במוכר", "אבל", "בנותן", "מתנה", "נותן", "את", "כולה", "האחין", "שחלקו", "זכו", "בשדה", "זכו", "בכולה", "המחזיק", "בנכסי", "הגר", "החזיק", "בשדה", "החזיק", "בכולה"]


def receives (gift specified : Bool) := gift || specified

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehuda-b-nekosa» then decide ((context71ap6.drop 8).take 3 = ["יהודה", "בן", "נקוסא"]) else
  if p = «rabi» then decide ((context71ap6.drop 11).take 2 = ["לפני", "רבי"]) else
  false

theorem parallelSilence (gift : Bool) :
    (inPassage «rabbi-yehuda-b-nekosa» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 6).take 7 = ["זה", "לא", "פירש", "וזה", "לא", "פירש", "הוא"]) ∧
    (receives gift false = gift) := by
  refine ⟨by decide, ?_⟩
  cases gift <;> decide

theorem burden (gift : Bool) :
    (inPassage «rabbi-yehuda-b-nekosa» = true ∧
     inPassage «rabi» = true ∧
     (context71ap4.drop 2).take 6 = ["אבל", "בנותן", "מתנה", "נותן", "את", "כולה"] ∧
     (words.drop 14).take 9 = ["זה", "היה", "לו", "לפרש", "וזה", "לא", "היה", "לו", "לפרש"]) ∧
    ((receives gift true ≠ receives gift false ↔ gift = false)) := by
  refine ⟨by decide, ?_⟩
  cases gift <;> decide

end Talmud.WhoShouldHaveSpecified
