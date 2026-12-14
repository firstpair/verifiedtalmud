import VerifiedTalmud.Catalog
/-! 97b:3–4. A true flag marks a case where a sin offering would be left to die. Take a lamb found after midday and before the slaughter. Rabbi Yoḥanan fixes the status at the slaughter. -/
namespace Talmud.MiddayOrSlaughterFixes
open Catalog

def paragraph3 : List String := ["והא", "רועה", "לרבי", "שמעון", "לית", "ליה", "כלל", "שמואל", "נמי", "חדא", "קאמר", "כל", "שבחטאת", "מתה", "בפסח", "קרב", "שלמים"]
def paragraph4 : List String := ["ומאי", "קמ\"ל", "לאפוקי", "מדר'", "יוחנן", "דאמר", "אין", "הפסח", "קרב", "שלמים", "אלא", "שנמצא", "אחר", "שחיטה", "אבל", "קודם", "שחיטה", "לא", "אלמא", "שחיטה", "קבע", "קמ\"ל", "חצות", "קבע"]

def words : List String := paragraph3 ++ paragraph4
abbrev pesachPeace (sinDies : Bool) := sinDies
abbrev pesachGrazes (sinDies : Bool) := !sinDies
abbrev fixedByMidday (afterMidday afterSlaughter : Bool) := afterMidday
abbrev fixedBySlaughter (afterMidday afterSlaughter : Bool) := afterSlaughter

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 7).take 2 = ["שמואל", "נמי"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 2).take 3 = ["לרבי", "שמעון", "לית"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 21).take 3 = ["יוחנן", "דאמר", "אין"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 11).take 6 = ["כל", "שבחטאת", "מתה", "בפסח", "קרב", "שלמים"]) ∧
    (pesachPeace d ≠ pesachGrazes d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (x : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 39).take 2 = ["חצות", "קבע"]) ∧
    (fixedByMidday true false = true ∧ fixedBySlaughter true false = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.MiddayOrSlaughterFixes
