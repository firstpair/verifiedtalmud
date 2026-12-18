import VerifiedTalmud.Catalog
import VerifiedTalmud.RapistAndSeducerLearnFromEachOther
/-! 40a:1. Rava of Parzakya’s question continues from 39b:11. Rav Ashi reads his consent as necessary in the seduction case. Assume eligibility and any other required consents. With consent by the woman still required, compare refusal with the preceding model of compulsion. This models the textual argument. -/
namespace Talmud.ToHimWithHisConsent
open Catalog

def words : List String := ["להא", "מילתא", "נמי", "ליגמרו", "מהדדי", "אמר", "קרא", "(שמות", "כב,", "טו)", "מהר", "ימהרנה", "לו", "לאשה", "לו", "מדעתו:"]

abbrev follows1663 (assault woman man : Bool) := woman && (assault || man)
def inPassage (p : Person) : Bool := [«rava-of-parzakya»,«rav-ashi»].contains p

theorem textualCase (w m : Bool) :
    (inPassage «rava-of-parzakya» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 0).take 5 = ["להא", "מילתא", "נמי", "ליגמרו", "מהדדי"] ∧
     (words.drop 14).take 2 = ["לו", "מדעתו:"]) ∧
    (follows1663 true w m ≠ follows1663 false w m ↔ w = true ∧ m = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases m <;> decide

theorem consequence (a w : Bool) :
    (inPassage «rava-of-parzakya» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 10).take 6 = ["מהר", "ימהרנה", "לו", "לאשה", "לו", "מדעתו:"]) ∧
    (follows1663 a w false = Talmud.RapistAndSeducerLearnFromEachOther.mustMarry a w) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases w <;> decide

end Talmud.ToHimWithHisConsent
