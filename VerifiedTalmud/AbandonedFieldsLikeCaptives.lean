import VerifiedTalmud.Catalog
/-! 39a:3–4. The first flag marks fields abandoned under compulsion, the second Rabban Shimon ben Gamliel’s view (the second of that name, as in the mishna). For him they are like captives’ fields, and the relative who works them is not removed. Like them in that the relative is not removed; unlike them in that he is paid as a sharecropper rather than keeping all. -/
namespace Talmud.AbandonedFieldsLikeCaptives
open Catalog

def paragraph3 : List String := ["אלא", "אנטושים", "למאן", "אילימא", "לרבנן", "הא", "אמרי", "מוציאין", "אותו", "מידו", "אי", "רבן", "שמעון", "בן", "גמליאל", "הא", "אמר", "שמעתי", "שהנטושים", "כשבויין"]
def paragraph4 : List String := ["כשבויין", "ולא", "שבויין", "כשבויין", "דאין", "מוציאין", "אותן", "מידו", "ולא", "שבויין", "דאילו", "התם", "זריז", "ונשכר", "ואילו", "הכא", "שיימינן", "ליה", "כאריס"]

def words : List String := paragraph3 ++ paragraph4
abbrev evicted (abandonedFields followsRSBG : Bool) : Bool := abandonedFields && !followsRSBG

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 10).take 5 = ["אי", "רבן", "שמעון", "בן", "גמליאל"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 15).take 5 = ["הא", "אמר", "שמעתי", "שהנטושים", "כשבויין"]) ∧
    (evicted true r = !r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 23).take 5 = ["כשבויין", "דאין", "מוציאין", "אותן", "מידו"]) ∧
    (evicted true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AbandonedFieldsLikeCaptives
