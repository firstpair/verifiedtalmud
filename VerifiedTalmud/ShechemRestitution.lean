import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ShechemRestitution
open Catalog

/- SOURCE: Sotah 13b:2–4.
MODELING: Model honor as strict priority levels for Joseph's burial, not literal head counts. Combine this with Hama's return-to-origin condition, keeping both independent. -/

def honor (p : Person) (family : Nat) (crowd : Nat) (leader : Nat) := p=«moses» ∧ family<crowd ∧ crowd<leader

def site (p : Person) (origin : Nat) (burial : Nat) := p=«rabbi-hama-b-r-hanina» ∧ origin=burial

def attribution2 : List String := ["ואי", "לא", "עסיק", "ביה", "משה", "ישראל", "לא", "הוו", "מיעסקי", "ביה", "והכתיב", "(יהושע", "כד,", "לב)", "ואת", "עצמות", "יוסף", "אשר", "העלו", "בני", "ישראל", "ממצרים", "קברו", "בשכם", "ותו", "אי", "לא", "איעסקו", "ביה", "ישראל", "בניו", "לא", "הוו", "מיעסקי", "ביה", "והכתיב", "(יהושע", "כד,", "לב)", "ויהיו", "לבני", "יוסף", "לנחלה"]
def attribution4 : List String := ["קברו", "בשכם", "מאי", "שנא", "בשכם", "אמר", "ר'", "חמא", "בר'", "חנינא", "משכם", "גנבוהו", "ולשכם", "נחזיר", "אבידתו"]

def participant (p : Person) : Bool :=
  if p = «joseph» then decide ((attribution2.drop 15).take 2 = ["עצמות", "יוסף"]) else
  if p = «joshua» then decide ((attribution2.drop 11).take 4 = ["(יהושע", "כד,", "לב)", "ואת"]) else
  if p = «rabbi-hama-b-r-hanina» then decide ((attribution4.drop 7).take 3 = ["חמא", "בר'", "חנינא"]) else
  false

theorem twoComparisons (family : Nat) (crowd : Nat) (leader : Nat) : (participant «joseph» = true ∧
     participant «joshua» = true ∧
     participant «rabbi-hama-b-r-hanina» = true) ∧
    (honor «moses» family crowd leader → family+2≤leader) := by
  refine ⟨by decide, ?_⟩
  unfold honor at *
  grind

theorem changeOfAgent (family : Nat) (crowd : Nat) (leader : Nat) (origin : Nat) (burial : Nat) : (participant «joseph» = true ∧
     participant «joshua» = true ∧
     participant «rabbi-hama-b-r-hanina» = true) ∧
    (honor «moses» family crowd leader → site «rabbi-hama-b-r-hanina» origin burial → ∀ b : Nat, site «rabbi-hama-b-r-hanina» origin b → b=burial ∧ family<crowd ∧ crowd≠leader) := by
  refine ⟨by decide, ?_⟩
  unfold honor site at *
  grind

end Talmud.ShechemRestitution
