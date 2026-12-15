import VerifiedTalmud.Catalog
/-! 18a:29. The book citation and household owner are named. The maidservant supplies the wording. Take the middle pair in the closing instruction, preserving the conjunction on the verb. -/
namespace Talmud.BroomAndSweepingInTheHouseholdReport
open Catalog

def words : List String := ["לא", "הוו", "ידעי", "רבנן", "מאי", "(ישעיהו", "יד,", "כג)", "וטאטאתיה", "במטאטא", "השמד", "שמעוה", "לאמתא", "דבי", "רבי", "דהוות", "אמרה", "לחברתה", "שקולי", "טאטיתא", "וטאטי", "ביתא"]

abbrev setting := («isaiah»,«rabi»)
abbrev instruction := words.reverse.take 4

def inPassage (p : Person) : Bool :=
  if p = «isaiah» then decide ((words.drop 5).take 1 = ["(ישעיהו"]) else
  if p = «rabi» then decide ((words.drop 14).take 1 = ["רבי"]) else
  false

theorem textualCase  :
    (inPassage «isaiah» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 4).take 7 = ["מאי", "(ישעיהו", "יד,", "כג)", "וטאטאתיה", "במטאטא", "השמד"] ∧
     (words.drop 11).take 4 = ["שמעוה", "לאמתא", "דבי", "רבי"]) ∧
    (setting = («isaiah»,«rabi») ∧ «isaiah» ≠ «rabi») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «isaiah» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 18).take 4 = ["שקולי", "טאטיתא", "וטאטי", "ביתא"]) ∧
    ((instruction.reverse.drop 1).take 2 = ["טאטיתא","וטאטי"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BroomAndSweepingInTheHouseholdReport
