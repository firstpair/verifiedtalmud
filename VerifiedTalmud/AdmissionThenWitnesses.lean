import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 75a:5–6. View 1 is Rav and view 2 is Shmuel. One who has convicted himself is excluded whether or not witnesses come afterwards. -/
namespace Talmud.AdmissionThenWitnesses
open Catalog

def paragraph5 : List String := ["איתמר", "מודה", "בקנס", "ואח\"כ", "באו", "עדים", "רב", "אמר", "פטור", "ושמואל", "אמר", "חייב"]
def paragraph6 : List String := ["אמר", "רבא", "בר", "אהילאי", "מאי", "טעמא", "דרב", "(שמות", "כב,", "ג)", "אם", "המצא", "בעדים", "תמצא", "בדיינין", "פרט", "למרשיע", "את", "עצמו"]

def words : List String := paragraph5 ++ paragraph6
abbrev finePaid (view : Nat) (admittedFirst witnessesCame : Bool) := witnessesCame && (!admittedFirst || decide (view = 2))

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 6).take 3 = ["רב", "אמר", "פטור"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 9).take 1 = ["ושמואל"]) else
  if p = «rava-b-ahilai» then decide ((words.drop 13).take 3 = ["רבא", "בר", "אהילאי"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rava-b-ahilai» = true ∧
     (words.drop 6).take 6 = ["רב", "אמר", "פטור", "ושמואל", "אמר", "חייב"]) ∧
    (finePaid 1 true true = false ∧ finePaid 2 true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rava-b-ahilai» = true ∧
     (words.drop 25).take 6 = ["תמצא", "בדיינין", "פרט", "למרשיע", "את", "עצמו"]) ∧
    (finePaid 1 true w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.AdmissionThenWitnesses
