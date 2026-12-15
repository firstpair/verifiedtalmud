import VerifiedTalmud.Catalog
/-! 30b:8–9. If the father was an impure nazirite and the son a pure one, or the reverse, may the son use his father’s funds? The question stands unresolved. The flags mark the purity of each naziriteship; the model records only whether they match. Rav Ashi; anyone the model marks as asking it is he. -/
namespace Talmud.RavAshiOnPureAndImpureNazirites
open Catalog

def paragraph8 : List String := ["אביו", "נזיר", "עולם", "והוא", "נזיר", "סתם", "אביו", "נזיר", "סתם", "והוא", "נזיר", "עולם", "מאי", "כי", "גמירין", "הילכתא", "בסתם", "נזירות", "או", "דילמא", "לא", "שנא"]
def paragraph9 : List String := ["ואם", "תימצי", "לומר", "הכא", "אידי", "ואידי", "נזירות", "טהרה", "בעי", "רב", "אשי", "אביו", "נזיר", "טמא", "והוא", "נזיר", "טהור", "אביו", "נזיר", "טהור", "והוא", "נזיר", "טמא", "מאי", "תיקו:"]

def words : List String := paragraph8 ++ paragraph9
abbrev sameKind (fatherPure sonPure : Bool) : Bool := fatherPure == sonPure
abbrev asked (p : Person) : Bool := decide (p = «rav-ashi»)

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 30).take 3 = ["בעי", "רב", "אשי"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 33).take 6 = ["אביו", "נזיר", "טמא", "והוא", "נזיר", "טהור"]) ∧
    (sameKind false true = false ∧ sameKind p p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 30).take 3 = ["בעי", "רב", "אשי"]) ∧
    (∀ p : Person, asked p = true → p = «rav-ashi») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

end Talmud.RavAshiOnPureAndImpureNazirites
