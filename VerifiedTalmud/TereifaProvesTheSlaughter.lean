import VerifiedTalmud.Catalog
/-! 73a:12–14. Slaughter purifies a tereifa from the impurity of a carcass but does not permit it to be eaten, so purity and permission to eat come apart. The flags say whether the slaughter has taken place and whether the piece is part of the mother’s own body. A piece cut from the fetus in her womb may be eaten; one cut from her spleen or kidneys may not. -/
namespace Talmud.TereifaProvesTheSlaughter
open Catalog

def paragraph12 : List String := ["תניא", "נמי", "הכי", "אמר", "להן", "רבי", "מאיר", "וכי", "מי", "טיהרו", "לאבר", "זה", "מידי", "נבלה", "אמרו", "לו", "שחיטת", "אמו", "א\"כ", "תתירנו", "באכילה", "אמרו", "לו", "טרפה", "תוכיח", "ששחיטתה", "מטהרתה", "מידי", "נבלה", "ואינה", "מתירתה", "באכילה"]
def paragraph13 : List String := ["אמר", "להן", "אם", "טיהרה", "שחיטת", "טרפה", "אותה", "ואת", "האבר", "המדולדל", "בה", "דבר", "שגופה", "תטהר", "את", "העובר", "שאינו", "גופה"]
def paragraph14 : List String := ["אמרו", "לו", "הרבה", "מצלת", "על", "שאינו", "גופה", "יותר", "מגופה", "שהרי", "שנינו", "חותך", "מן", "העובר", "שבמעיה", "מותר", "באכילה", "מן", "הטחול", "ומן", "הכליות", "אסור", "באכילה"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev purifies (slaughtered tereifa : Bool) : Bool := slaughtered
abbrev permitsEating (slaughtered tereifa : Bool) : Bool := slaughtered && !tereifa

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 3).take 4 = ["אמר", "להן", "רבי", "מאיר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 23).take 9 = ["טרפה", "תוכיח", "ששחיטתה", "מטהרתה", "מידי", "נבלה", "ואינה", "מתירתה", "באכילה"]) ∧
    (purifies true true = true ∧ permitsEating true true = false ∧ permitsEating true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 52).take 7 = ["הרבה", "מצלת", "על", "שאינו", "גופה", "יותר", "מגופה"]) ∧
    (permitsEating true false = true ∧ permitsEating true true = false ∧ purifies false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TereifaProvesTheSlaughter
