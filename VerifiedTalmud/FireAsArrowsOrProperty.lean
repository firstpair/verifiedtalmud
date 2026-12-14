import VerifiedTalmud.Catalog
/-! 22a:3–4. Value 1 stands for his arrows and value 2 for his property. Reish Lakish says fire does not travel by the person’s force; Rabbi Yoḥanan says it lacks the substance of property. -/
namespace Talmud.FireAsArrowsOrProperty
open Catalog

def paragraph3 : List String := ["אתמר", "ר'", "יוחנן", "אמר", "אשו", "משום", "חציו", "וריש", "לקיש", "אמר", "אשו", "משום", "ממונו"]
def paragraph4 : List String := ["וריש", "לקיש", "מאי", "טעמא", "לא", "אמר", "כרבי", "יוחנן", "אמר", "לך", "חציו", "מכחו", "קאזלי", "האי", "לא", "מכחו", "קאזיל", "ורבי", "יוחנן", "מאי", "טעמא", "לא", "אמר", "כריש", "לקיש", "אמר", "לך", "ממונא", "אית", "ביה", "ממשא", "הא", "לית", "ביה", "ממשא"]

def words : List String := paragraph3 ++ paragraph4
def ground (p : Person) : Nat := if p = «rabbi-yochanan-b-napacha» then 1 else if p = «rabbi-shimon-b-lakish» then 2 else 0
abbrev unlike (byHisForce hasSubstance : Bool) := !byHisForce && !hasSubstance

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 3 = ["יוחנן", "אמר", "אשו"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 7).take 2 = ["וריש", "לקיש"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 4).take 9 = ["אשו", "משום", "חציו", "וריש", "לקיש", "אמר", "אשו", "משום", "ממונו"]) ∧
    (ground «rabbi-yochanan-b-napacha» = 1 ∧ ground «rabbi-shimon-b-lakish» = 2 ∧ ground «rabbi-yochanan-b-napacha» ≠ ground «rabbi-shimon-b-lakish») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 23).take 7 = ["חציו", "מכחו", "קאזלי", "האי", "לא", "מכחו", "קאזיל"]) ∧
    (unlike f s = true ↔ f = false ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases s <;> decide

end Talmud.FireAsArrowsOrProperty
