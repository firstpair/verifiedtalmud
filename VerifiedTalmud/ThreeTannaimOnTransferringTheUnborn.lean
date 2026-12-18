import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 62b:11. Rabbi and Rabbi Meir are among the three he names. Rabbi Eliezer ben Ya’akov, the third, is not modeled because the catalog has two entries for that name. For one who holds the principle it is valid; otherwise only things already in the world can be transferred. -/
namespace Talmud.ThreeTannaimOnTransferringTheUnborn
open Catalog

def words : List String := ["אמר", "אביי", "רבי", "אליעזר", "בן", "יעקב", "ורבי", "ורבי", "מאיר", "כולהו", "סבירא", "להו", "אדם", "מקנה", "דשלב\"ל", "רבי", "אליעזר", "בן", "יעקב", "הא", "דאמרן", "רבי", "דתניא"]

abbrev holdsTransferNotInWorld (p : Person) : Bool := if p = «rabi» then true else if p = «rabbi-meir» then true else false
abbrev transferValid (notYetInWorld holdsPrinciple : Bool) := !notYetInWorld || holdsPrinciple

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 2 = ["אמר", "אביי"]) else
  if p = «rabi» then decide ((words.drop 6).take 1 = ["ורבי"]) else
  if p = «rabbi-meir» then decide ((words.drop 7).take 2 = ["ורבי", "מאיר"]) else
  false


def participant (p : Person) : Bool :=
  if p = «eliezer-ben-yaakov-teruma-detached» then decide ((words.drop 2).take 5 = ["רבי", "אליעזר", "בן", "יעקב", "ורבי"]) else
  false

theorem textualCase  :
    (participant «eliezer-ben-yaakov-teruma-detached» = true) ∧
    ((inPassage «abaye» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 9).take 5 = ["כולהו", "סבירא", "להו", "אדם", "מקנה"]) ∧
    (holdsTransferNotInWorld «rabi» = true ∧ holdsTransferNotInWorld «rabbi-meir» = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Bool) :
    (participant «eliezer-ben-yaakov-teruma-detached» = true) ∧
    ((inPassage «abaye» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 15).take 6 = ["רבי", "אליעזר", "בן", "יעקב", "הא", "דאמרן"]) ∧
    (transferValid true (holdsTransferNotInWorld «rabbi-meir») = true ∧ transferValid n false = !n)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.ThreeTannaimOnTransferringTheUnborn
