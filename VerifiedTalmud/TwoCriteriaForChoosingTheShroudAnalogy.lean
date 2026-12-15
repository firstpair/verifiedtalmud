import VerifiedTalmud.Catalog
/-! 48a:1–2. A shroud is an accessory. The heifer itself is the principal object of its rite. Abaye compares proper conduct and excludes idolatrous service. Limit the alternatives to these two sources. -/
namespace Talmud.TwoCriteriaForChoosingTheShroudAnalogy
open Catalog

def paragraph1 : List String := ["משמשין", "ממשמשין", "גמרינן", "לאפוקי", "עגלה", "ערופה", "דהיא", "גופה", "קדושה"]
def paragraph2 : List String := ["ואביי", "מ\"ט", "לא", "גמר", "מעבודת", "כוכבים", "אמר", "לך", "מידי", "דאורחיה", "ממידי", "דאורחיה", "גמרינן", "לאפוקי", "עבודת", "כוכבים", "דלאו", "אורחא:"]

def words : List String := paragraph1 ++ paragraph2
inductive Source where | accessory | heifer deriving DecidableEq
abbrev matchByRole (s : Source) := s = .accessory
abbrev matchByConduct (s : Source) := s = .heifer

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 9).take 1 = ["ואביי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 3 = ["משמשין", "ממשמשין", "גמרינן"] ∧
     (words.drop 6).take 3 = ["דהיא", "גופה", "קדושה"]) ∧
    (matchByRole .accessory ∧ ¬ matchByRole .heifer) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Source) :
    (inPassage «abaye» = true ∧
     (words.drop 17).take 5 = ["מידי", "דאורחיה", "ממידי", "דאורחיה", "גמרינן"]) ∧
    (matchByConduct s ↔ ¬ matchByRole s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TwoCriteriaForChoosingTheShroudAnalogy
