import VerifiedTalmud.Catalog
/-! 20a:1–2. In the objection the stain resembles the external substance and is assumed to be in the red class. The reply assigns the comparison to other colors. The scope of the red test remains fixed. -/
namespace Talmud.TheStainAndTheSycamoreSap
open Catalog

def paragraph1 : List String := ["בקילור", "ורבי", "תלה", "בשרף", "שקמה", "מאי", "לאו", "אאדום"]
def paragraph2 : List String := ["לא", "אשאר", "דמים"]

def words : List String := paragraph1 ++ paragraph2
inductive Shade where | red | other deriving DecidableEq
abbrev challengesRedTest (similar : Bool) (shade : Shade) := similar = true ∧ shade = .red

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 1).take 1 = ["ורבי"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     (words.drop 1).take 7 = ["ורבי", "תלה", "בשרף", "שקמה", "מאי", "לאו", "אאדום"]) ∧
    (challengesRedTest true .red) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 8).take 3 = ["לא", "אשאר", "דמים"]) ∧
    (¬ challengesRedTest s .other) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TheStainAndTheSycamoreSap
