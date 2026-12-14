import VerifiedTalmud.Catalog
/-! 70a:2–3. The first flag marks movable property and the second that the property is in the owner’s possession. Ameimar explains the rule to Rav Ashi by Rabbi Yoḥanan’s statement. The first flag marks ownership and the second possession. Consecration needs both; the robber lacks ownership and the owner lacks possession. -/
namespace Talmud.PowerOfAttorneyForMovables
open Catalog

def paragraph2 : List String := ["אמרי", "נהרדעי", "לא", "כתבינן", "אורכתא", "אמטלטלי", "אמר", "רב", "אשי", "לאמימר", "מאי", "טעמא", "אמר", "ליה", "משום", "דרבי", "יוחנן"]
def paragraph3 : List String := ["דא\"ר", "יוחנן", "גזל", "ולא", "נתייאשו", "הבעלים", "שניהם", "אינן", "יכולין", "להקדיש", "זה", "לפי", "שאינו", "שלו", "וזה", "לפי", "שאינו", "ברשותו"]

def words : List String := paragraph2 ++ paragraph3
abbrev writeAttorney (movables inPossession : Bool) := !movables || inPossession
abbrev canConsecrate (owns inPossession : Bool) := owns && inPossession

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 7).take 2 = ["רב", "אשי"]) else
  if p = «amemar» then decide ((words.drop 9).take 1 = ["לאמימר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 16).take 1 = ["יוחנן"]) else
  false

theorem textualCase (m p : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «amemar» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 6 = ["אמרי", "נהרדעי", "לא", "כתבינן", "אורכתא", "אמטלטלי"]) ∧
    (writeAttorney m p = false ↔ m = true ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases p <;> decide

theorem consequence (o p : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «amemar» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 23).take 12 = ["שניהם", "אינן", "יכולין", "להקדיש", "זה", "לפי", "שאינו", "שלו", "וזה", "לפי", "שאינו", "ברשותו"]) ∧
    (canConsecrate true false = false ∧ canConsecrate false true = false ∧ (canConsecrate o p = true ↔ o = true ∧ p = true)) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases p <;> decide

end Talmud.PowerOfAttorneyForMovables
