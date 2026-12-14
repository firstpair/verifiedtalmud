import VerifiedTalmud.Catalog
/-! 21b:6–7. The first flag marks sowing, the second maintaining the growth; Rabbi Akiva flogs for either. “Diverse kinds, your field” is read to include maintaining, beyond sowing alone. -/
namespace Talmud.SustainingDiverseKinds
open Catalog

def paragraph6 : List String := ["מאי", "רבי", "עקיבא", "דתניא", "המנכש", "והמחפה", "בכלאים", "לוקה", "רבי", "עקיבא", "אומר", "אף", "המקיים"]
def paragraph7 : List String := ["מאי", "טעמא", "דר'", "עקיבא", "דתניא", "(ויקרא", "יט,", "יט)", "שדך", "לא", "תזרע", "כלאים", "אין", "לי", "אלא", "זורע", "מקיים", "מנין", "ת\"ל", "((ויקרא", "יט,", "יט)", "בהמתך", "לא", "תרביע)", "כלאים", "שדך", "לא", "(תזרע", "כלאים)"]

def words : List String := paragraph6 ++ paragraph7
abbrev flogged (sows sustains : Bool) := sows || sustains

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 8).take 4 = ["רבי", "עקיבא", "אומר", "אף"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 8).take 5 = ["רבי", "עקיבא", "אומר", "אף", "המקיים"]) ∧
    (flogged s true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 25).take 6 = ["אין", "לי", "אלא", "זורע", "מקיים", "מנין"]) ∧
    (flogged true false = true ∧ flogged false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SustainingDiverseKinds
