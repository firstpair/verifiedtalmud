import VerifiedTalmud.Catalog
/-! 5b:2. The first concern is knowledge of writing for the particular woman. The second concerns availability of witnesses for authentication. The paragraph leaves the speakers unassigned. Where the two concerns coincide, exchanging the order of the reasons gives the same pair. No assignment to Rabbi Yoḥanan or Rabbi Yehoshua ben Levi follows in that case. -/
namespace Talmud.TwoReasonsForTheAgentsDeclaration
open Catalog

def words : List String := ["בפלוגתא", "דר'", "יוחנן", "ור'", "יהושע", "בן", "לוי", "חד", "אמר", "לפי", "שאין", "בקיאין", "לשמה", "וחד", "אמר", "לפי", "שאין", "עדים", "מצויין", "לקיימו"]

abbrev reasons168 (expert witnesses : Bool) := (!expert, !witnesses)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 1 = ["יוחנן"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 4).take 3 = ["יהושע", "בן", "לוי"]) else
  false

theorem textualCase (e w : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 9).take 4 = ["לפי", "שאין", "בקיאין", "לשמה"] ∧
     (words.drop 15).take 5 = ["לפי", "שאין", "עדים", "מצויין", "לקיימו"]) ∧
    ((reasons168 e w).1 ≠ (reasons168 e w).2 ↔ e ≠ w) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases w <;> decide

theorem consequence (e w : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 2).take 7 = ["יוחנן", "ור'", "יהושע", "בן", "לוי", "חד", "אמר"] ∧
     (words.drop 13).take 7 = ["וחד", "אמר", "לפי", "שאין", "עדים", "מצויין", "לקיימו"]) ∧
    (reasons168 e w = (reasons168 e w).swap ↔ e = w) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases w <;> decide

end Talmud.TwoReasonsForTheAgentsDeclaration
