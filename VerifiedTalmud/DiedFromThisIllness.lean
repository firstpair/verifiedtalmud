import VerifiedTalmud.Catalog
/-! 72a:8–9. Doubtful. The flag says whether the same; valid. -/
namespace Talmud.DiedFromThisIllness
open Catalog

def paragraph8 : List String := ["מהיום", "ולאחר", "מיתה", "גט", "ואינו", "גט", "ואם", "מת", "חולצת", "ולא", "מתייבמת"]
def paragraph9 : List String := ["זה", "גיטיך", "מהיום", "אם", "מתי", "מחולי", "זה", "ועמד", "והלך", "בשוק", "וחלה", "ומת", "אומדין", "אותו", "אם", "מחמת", "חולי", "הראשון", "מת", "ה\"ז", "גט", "ואם", "לאו", "אינו", "גט:"]

def words : List String := paragraph8 ++ paragraph9
abbrev valid4359 (sameIllness : Bool) : Bool := sameIllness

theorem textualCase  :
    ((words.drop 0).take 6 = ["מהיום", "ולאחר", "מיתה", "גט", "ואינו", "גט"]) ∧
    (valid4359 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 25).take 7 = ["אם", "מחמת", "חולי", "הראשון", "מת", "ה\"ז", "גט"]) ∧
    (valid4359 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DiedFromThisIllness
