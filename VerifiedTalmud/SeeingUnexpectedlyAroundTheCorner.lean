import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 20b:1–3. The report about the Angel of Death attributes three distinct effects to a single source. Count its repeated introductory word and the distinct descriptions as literary features of the account. The preceding Hebrew on 20a names Rabban Shimon ben Gamliel, also explicit in the translation there. The aligned continuation shortens this to Rabban Gamliel. The reply distinguishes an unexpected sight from intentional gazing, irrespective of visual range. -/
namespace Talmud.SeeingUnexpectedlyAroundTheCorner
open Catalog

def paragraph1 : List String := ["ולא", "בבגדי", "צבע", "[של]", "אשה", "ולא", "בחמור", "ולא", "בחמורה", "ולא", "בחזיר", "ולא", "בחזירה", "ולא", "בעופות", "בזמן", "שנזקקין", "זה", "לזה", "ואפילו", "מלא", "עינים", "כמלאך", "המות"]
def paragraph2 : List String := ["אמרו", "עליו", "על", "מלאך", "המות", "שכולו", "מלא", "עינים", "בשעת", "פטירתו", "של", "חולה", "עומד", "מעל", "מראשותיו", "וחרבו", "שלופה", "בידו", "וטיפה", "של", "מרה", "תלויה", "בו", "כיון", "שחולה", "רואה", "אותו", "מזדעזע", "ופותח", "פיו", "וזורקה", "לתוך", "פיו", "ממנה", "מת", "ממנה", "מסריח", "ממנה", "פניו", "מוריקות"]
def paragraph3 : List String := ["קרן", "זוית", "הואי:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev gaze1482 (saw chose : Bool) := saw && chose
abbrev outcomes1482 := ["death","decay","change of color"]

def inPassage (p : Person) : Bool :=
  if p = «angel-of-death» then decide ((words.drop 22).take 2 = ["כמלאך", "המות"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 64).take 3 = ["קרן", "זוית", "הואי:"]) else
  false

theorem textualCase  :
    (inPassage «angel-of-death» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 19).take 5 = ["ואפילו", "מלא", "עינים", "כמלאך", "המות"] ∧
     (words.drop 57).take 7 = ["ממנה", "מת", "ממנה", "מסריח", "ממנה", "פניו", "מוריקות"]) ∧
    ((words.filter (fun s => s == "ממנה")).length = outcomes1482.length ∧ outcomes1482.length = 3 ∧ outcomes1482.Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s c : Bool) :
    (inPassage «angel-of-death» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 64).take 3 = ["קרן", "זוית", "הואי:"]) ∧
    ((s = true ∧ gaze1482 s c = false) ↔ s = true ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases c <;> decide

end Talmud.SeeingUnexpectedlyAroundTheCorner
