import VerifiedTalmud.Catalog
/-! 48a:2–3. The first flag selects Rabbi Shimon ben Elazar’s view, the second marks a slave rather than a son. Neither a grown son nor a grown slave is circumcised by force; the verse is kept for Shmuel’s teaching. -/
namespace Talmud.CircumcisingASlaveAgainstHisWill
open Catalog

def paragraph2 : List String := ["אמר", "רבא", "מאי", "טעמא", "דרבי", "שמעון", "בן", "אלעזר", "דכתיב", "(שמות", "יב,", "מד)", "כל", "עבד", "איש", "מקנת", "כסף", "עבד", "איש", "ולא", "עבד", "אשה", "אלא", "עבד", "איש", "אתה", "מל", "בעל", "כרחו", "ואי", "אתה", "מל", "בן", "איש", "בעל", "כרחו"]
def paragraph3 : List String := ["ורבנן", "אמר", "עולא", "כשם", "שאי", "אתה", "מל", "בן", "איש", "בעל", "כרחו", "כך", "אי", "אתה", "מל", "עבד", "איש", "בעל", "כרחו", "ואלא", "הכתיב", "כל", "עבד", "איש", "ההוא", "מיבעי", "ליה", "לכדשמואל"]

def words : List String := paragraph2 ++ paragraph3
abbrev mayForce (shimonBenElazar slave : Bool) := shimonBenElazar && slave

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 4 = ["אמר", "רבא", "מאי", "טעמא"]) else
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 4).take 4 = ["דרבי", "שמעון", "בן", "אלעזר"]) else
  if p = «ulla» then decide ((words.drop 37).take 3 = ["אמר", "עולא", "כשם"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 63).take 1 = ["לכדשמואל"]) else
  false

theorem textualCase (v s : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-shimon-b-elazar» = true ∧
     inPassage «ulla» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 23).take 13 = ["עבד", "איש", "אתה", "מל", "בעל", "כרחו", "ואי", "אתה", "מל", "בן", "איש", "בעל", "כרחו"]) ∧
    (mayForce v s = true ↔ (v = true ∧ s = true)) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-shimon-b-elazar» = true ∧
     inPassage «ulla» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 39).take 16 = ["כשם", "שאי", "אתה", "מל", "בן", "איש", "בעל", "כרחו", "כך", "אי", "אתה", "מל", "עבד", "איש", "בעל", "כרחו"]) ∧
    (mayForce false s = false ∧ mayForce false true = mayForce false false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.CircumcisingASlaveAgainstHisWill
