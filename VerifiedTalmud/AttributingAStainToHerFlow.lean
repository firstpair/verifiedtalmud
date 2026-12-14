import VerifiedTalmud.Catalog
/-! 53b:12–13. Rabbi (Rabbi Yehuda HaNasi) rules she attributes it within a twenty-four hour period. Views on the condition: 1 Reish Lakish, only if she examined herself; 2 Rabbi Yoḥanan, even if she did not. The first flag marks that she examined herself, the second Reish Lakish’s view. Reish Lakish requires the examination; Rabbi Yoḥanan does not. -/
namespace Talmud.AttributingAStainToHerFlow
open Catalog

def paragraph12 : List String := ["זימנין", "אשכחיה", "דיתיב", "וקאמר", "תולה", "כתמה", "בראייתה", "מעת", "לעת", "דברי", "רבי"]
def paragraph13 : List String := ["אמר", "ר\"ל", "והוא", "שבדקה", "ורבי", "יוחנן", "אמר", "אע\"פ", "שלא", "בדקה"]

def words : List String := paragraph12 ++ paragraph13
abbrev attributes (checked lakishView : Bool) : Bool := checked || !lakishView
abbrev viewOf (p : Person) : Nat := if p = «rabbi-shimon-b-lakish» then 1 else if p = «rabbi-yochanan-b-napacha» then 2 else 0

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 7).take 4 = ["מעת", "לעת", "דברי", "רבי"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 11).take 2 = ["אמר", "ר\"ל"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 15).take 3 = ["ורבי", "יוחנן", "אמר"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 4).take 5 = ["תולה", "כתמה", "בראייתה", "מעת", "לעת"]) ∧
    (viewOf «rabbi-shimon-b-lakish» = 1 ∧ viewOf «rabbi-yochanan-b-napacha» = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c l : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 13).take 8 = ["והוא", "שבדקה", "ורבי", "יוחנן", "אמר", "אע\"פ", "שלא", "בדקה"]) ∧
    (attributes c l = true ↔ (c = true ∨ l = false)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases l <;> decide

end Talmud.AttributingAStainToHerFlow
