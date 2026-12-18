import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 12a:6–7. Code 1 is redemption and 2 is offering them on the altar. The Sages rely on the court’s stipulation; Rabbi Shimon, named by abbreviation, does not. Rabbi Yitzḥak, taken as Rabbi Yitzḥak Nappaḥa, reports in Rabbi Yoḥanan’s name that they are offered when the altar is idle. -/
namespace Talmud.LambsLeftForTheAltar
open Catalog

def paragraph6 : List String := ["אלא", "ר'", "יוחנן", "גמרא", "גמיר", "לה", "לדברי", "ר\"ש", "אין", "נפדין", "לדברי", "חכמים", "נפדין"]
def paragraph7 : List String := ["ולר\"ש", "דלית", "ליה", "לב", "ב\"ד", "מתנה", "עליהן", "מאי", "עבדין", "להו", "א\"ר", "יצחק", "א\"ר", "יוחנן", "מקיצין", "בהן", "את", "המזבח"]

def words : List String := paragraph6 ++ paragraph7
abbrev fate (shimonView courtStipulates : Bool) : Nat := if courtStipulates && !shimonView then 1 else 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 1 = ["יוחנן"]) else
  if p = «rabbi-yitzhak-nappaha» then decide ((words.drop 24).take 1 = ["יצחק"]) else
  false


def participant (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((paragraph6.drop 6).take 2 = ["לדברי", "ר\"ש"]) else
  false

theorem textualCase  :
    (participant «shimon-bar-yochai» = true) ∧
    ((inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yitzhak-nappaha» = true ∧
     (words.drop 3).take 3 = ["גמרא", "גמיר", "לה"]) ∧
    (fate false true = 1 ∧ fate true false = 2)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    (participant «shimon-bar-yochai» = true) ∧
    ((inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yitzhak-nappaha» = true ∧
     (words.drop 27).take 4 = ["מקיצין", "בהן", "את", "המזבח"]) ∧
    (fate true c = 2)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.LambsLeftForTheAltar
