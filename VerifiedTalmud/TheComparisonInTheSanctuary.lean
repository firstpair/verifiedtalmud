import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 96b:5. The narrator identifies Zechariah’s blood. In the dialogue the sacrificial explanation is tested by expecting the sample to match. The failed comparison rejects the proposed sacrificial source under the stated expectation. It does not by itself identify the person. -/
namespace Talmud.TheComparisonInTheSanctuary
open Catalog

def words : List String := ["חזא", "דמיה", "דזכריה", "דהוה", "קא", "רתח", "אמר", "להו", "מאי", "האי", "אמרו", "ליה", "דם", "זבחים", "הוא", "דאישתפיך", "אמר", "להו", "אייתי", "ואנסי", "אי", "מדמו", "כסי", "ולא", "אידמו", "אמר", "להו", "גלו", "לי", "ואי", "לא", "סריקנא", "לכו", "לבשרייכו", "במסריקא", "דפרזלא"]

abbrev compatible358 (offering same : Bool) := !offering || same

def inPassage (p : Person) : Bool :=
  if p = «zechariah-son-of-jehoiada» then decide ((words.drop 2).take 1 = ["דזכריה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «zechariah-son-of-jehoiada» = true ∧
     (words.drop 0).take 6 = ["חזא", "דמיה", "דזכריה", "דהוה", "קא", "רתח"] ∧
     (words.drop 12).take 4 = ["דם", "זבחים", "הוא", "דאישתפיך"] ∧
     (words.drop 18).take 4 = ["אייתי", "ואנסי", "אי", "מדמו"]) ∧
    (compatible358 true s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (o : Bool) :
    (inPassage «zechariah-son-of-jehoiada» = true ∧
     (words.drop 22).take 3 = ["כסי", "ולא", "אידמו"]) ∧
    (compatible358 o false = true ↔ o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.TheComparisonInTheSanctuary
