import VerifiedTalmud.Catalog
/-! 92a:2–3. The first flag marks Rav Naḥman’s view, the second that the sun reappeared. Ze‘iri, citing the study hall, calls it an error rather than a ruling. Rav Naḥman holds it is a ruling, not an error. -/
namespace Talmud.SunReappearedCourtsError
open Catalog

def paragraph2 : List String := ["ניסת", "ע\"פ", "ב\"ד", "תצא", "וכו':", "אמר", "זעירי", "ליתא", "למתני'", "מדתני", "בי", "מדרשא", "דתני", "בי", "מדרשא", "הורו", "בית", "דין", "ששקעה", "חמה", "ולבסוף", "זרחה", "אין", "זו", "הוראה", "אלא", "טעות"]
def paragraph3 : List String := ["ורב", "נחמן", "אמר", "הוראה", "היא"]

def words : List String := paragraph2 ++ paragraph3
abbrev courtsError (followsNahman sunReappeared : Bool) : Bool := sunReappeared && !followsNahman

def inPassage (p : Person) : Bool :=
  if p = «zeiri» then decide ((words.drop 5).take 2 = ["אמר", "זעירי"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 27).take 3 = ["ורב", "נחמן", "אמר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «zeiri» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 22).take 5 = ["אין", "זו", "הוראה", "אלא", "טעות"]) ∧
    (courtsError false s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «zeiri» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 27).take 5 = ["ורב", "נחמן", "אמר", "הוראה", "היא"]) ∧
    (courtsError true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SunReappearedCourtsError
