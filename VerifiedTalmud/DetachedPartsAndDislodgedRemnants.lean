import VerifiedTalmud.Catalog
/-! 90a:14–15. Restrict the comparison to parts addressed again in the discussion of remnants. This is the inclusive clause of the baraita. Distinguish initial inclusion from the return of remnants dislodged from the fire. -/
namespace Talmud.DetachedPartsAndDislodgedRemnants
open Catalog

def paragraph14 : List String := ["ומאן", "תנא", "דשמעת", "ליה", "דאמר", "פרשו", "ירדו", "רבי", "היא", "דתניא", "והקטיר", "הכהן", "את", "הכל", "לרבות", "העצמות", "והגידים", "והקרנים", "והטלפים", "ואפילו", "פרשו"]
def paragraph15 : List String := ["והא", "מה", "אני", "מקיים", "ועשית", "עולותיך", "הבשר", "והדם", "בפוקעין", "הא", "כיצד", "עיכולי", "בשר", "אתה", "מחזיר", "ואי", "אתה", "מחזיר", "עיכולי", "גידים", "ועצמות"]

def words : List String := paragraph14 ++ paragraph15
inductive Part where | flesh | sinew | bone deriving DecidableEq
abbrev included (p : Part) := p ∈ [Part.flesh, .sinew, .bone]
abbrev restore (p : Part) := p = .flesh

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 7).take 2 = ["רבי", "היא"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     (words.drop 14).take 7 = ["לרבות", "העצמות", "והגידים", "והקרנים", "והטלפים", "ואפילו", "פרשו"]) ∧
    (included .sinew ∧ included .bone) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Part) :
    (inPassage «rabi» = true ∧
     (words.drop 32).take 10 = ["עיכולי", "בשר", "אתה", "מחזיר", "ואי", "אתה", "מחזיר", "עיכולי", "גידים", "ועצמות"]) ∧
    ((included p ∧ ¬ restore p) ↔ p = .sinew ∨ p = .bone) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.DetachedPartsAndDislodgedRemnants
