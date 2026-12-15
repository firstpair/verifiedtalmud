import VerifiedTalmud.Catalog
/-! 36a:1–2. Levi says there are two sources, so a moment’s pause should suffice; why then seven clean days? The Amora Levi is taken to be Levi ben Sisi. She needs the flow to stop for a moment so that the seven clean days can count; with no pause they do not count. -/
namespace Talmud.LeviTwoSourcesAndTheSevenCleanDays
open Catalog

def paragraph1 : List String := ["אלא", "ללוי", "דאמר", "שני", "מעינות", "הן", "למה", "לי", "שבעה", "במשהו", "סגיא"]
def paragraph2 : List String := ["הכי", "קאמר", "צריכה", "שתפסוק", "משהו", "שיעלו", "לה", "לשבעה", "נקיים"]

def words : List String := paragraph1 ++ paragraph2
abbrev askWhySeven (twoSources : Bool) (clean : Nat) : Bool := twoSources && decide (clean = 7)
abbrev counted (pause days : Nat) : Bool := decide (0 < pause) && decide (days = 7)

def inPassage (p : Person) : Bool :=
  if p = «levi-b-sisi» then decide ((words.drop 1).take 1 = ["ללוי"]) else
  false

theorem textualCase  :
    (inPassage «levi-b-sisi» = true ∧
     (words.drop 0).take 6 = ["אלא", "ללוי", "דאמר", "שני", "מעינות", "הן"]) ∧
    (askWhySeven true 7 = true ∧ askWhySeven false 7 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «levi-b-sisi» = true ∧
     (words.drop 13).take 7 = ["צריכה", "שתפסוק", "משהו", "שיעלו", "לה", "לשבעה", "נקיים"]) ∧
    (counted 1 7 = true ∧ counted 0 7 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LeviTwoSourcesAndTheSevenCleanDays
