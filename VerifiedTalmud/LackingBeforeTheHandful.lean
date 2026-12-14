import VerifiedTalmud.Catalog
/-! 9a:7–8. The flags mark Rabbi Yoḥanan’s view that the handful fixes the offering and a handful already taken. He lets the owner bring flour from home and fill it. The flags mark his view that the service vessel fixes the offering and flour already in the vessel. Once sanctified by the vessel, a lacking offering cannot be filled up. -/
namespace Talmud.LackingBeforeTheHandful
open Catalog

def paragraph7 : List String := ["איתמר", "מנחה", "שחסרה", "קודם", "קמיצה", "ר'", "יוחנן", "אמר", "יביא", "מתוך", "ביתו", "וימלאנה", "ריש", "לקיש", "אמר", "לא", "יביא", "מתוך", "ביתו", "וימלאנה"]
def paragraph8 : List String := ["ר'", "יוחנן", "אמר", "מביא", "מתוך", "ביתו", "וימלאנה", "קמיצה", "קבעה", "ליה", "ריש", "לקיש", "אמר", "לא", "יביא", "מתוך", "ביתו", "וימלאנה", "קדושת", "כלי", "קבעה", "ליה"]

def words : List String := paragraph7 ++ paragraph8
abbrev mayRefill (fixedByHandful handfulTaken : Bool) := fixedByHandful && !handfulTaken
abbrev fixedByVessel (vesselView inVessel : Bool) := vesselView && inVessel

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 2 = ["יוחנן", "אמר"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 12).take 2 = ["ריש", "לקיש"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 1).take 4 = ["מנחה", "שחסרה", "קודם", "קמיצה"]) ∧
    (mayRefill true false = true ∧ mayRefill false h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (v : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 38).take 4 = ["קדושת", "כלי", "קבעה", "ליה"]) ∧
    (fixedByVessel true true = true ∧ fixedByVessel false v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.LackingBeforeTheHandful
