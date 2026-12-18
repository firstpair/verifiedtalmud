import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 107a:6. The flags record trimming wicks and cleaning lamps. Let m be the value of the small copper hook in the teaching cited before Abaye’s explanation. -/
namespace Talmud.SmallCopperHook
open Catalog

def words : List String := ["נחושת", "לא", "יפחות", "ממעה", "כסף:", "תניא", "רבי", "אליעזר", "בן", "יעקב", "אומר", "לא", "יפחות", "מצינורא", "קטנה", "של", "נחשת", "למאי", "חזיא", "אמר", "אביי", "שמחטטין", "בה", "פתילות", "ומקנחין", "בה", "נרות:"]

abbrev useful (wicks lamps : Bool) := wicks || lamps

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 20).take 1 = ["אביי"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-yaakov-(i)» then decide ((words.drop 6).take 5 = ["רבי", "אליעזר", "בן", "יעקב", "אומר"]) else
  false

theorem textualCase (w l : Bool) :
    (participant «rabbi-eliezer-b-yaakov-(i)» = true) ∧
    ((inPassage «abaye» = true ∧
     (words.drop 21).take 6 = ["שמחטטין", "בה", "פתילות", "ומקנחין", "בה", "נרות:"]) ∧
    (useful w l = false ↔ w = false ∧ l = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases w <;> cases l <;> decide

theorem consequence (m x : Nat) :
    (participant «rabbi-eliezer-b-yaakov-(i)» = true) ∧
    ((inPassage «abaye» = true ∧
     (words.drop 11).take 6 = ["לא", "יפחות", "מצינורא", "קטנה", "של", "נחשת"]) ∧
    (m ≤ x → ¬ x < m)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SmallCopperHook
