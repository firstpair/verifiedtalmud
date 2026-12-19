import VerifiedTalmud.Catalog
/-! 53b:12. Follow the editorial syllable gloss for Rabbi Yose bar Asyan’s request for an innkeeper. The glosses are fixed inputs for this puzzle. Check concatenation in source order. Identifying the resulting sound with the innkeeper expression is the interpretation, not a spelling identity. -/
namespace Talmud.InnkeeperWordPuzzle
open Catalog

def words : List String := ["וכד", "הוה", "שאיל", "באושפיזא", "אמר", "הכי", "גבר", "פום", "דין", "חי", "מה", "זו", "טובה", "יש"]

def context53bp11 : List String := ["רבי", "יוסי", "בר", "אסיין", "כי", "הוה", "משתעי", "בלשון", "חכמה", "אמר", "עשו", "לי", "שור", "במשפט", "בטור", "מסכן"]
def gloss : String → String
  | "גבר" => "איש"
  | "פום" => "פה"
  | "דין" => "זה"
  | "חי" => "נא"
  | _ => ""
def clues := (words.drop 6).take 4
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-asyan» then decide ((context53bp11.drop 0).take 4 = ["רבי", "יוסי", "בר", "אסיין"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-asyan» = true ∧
     (words.drop 0).take 4 = ["וכד", "הוה", "שאיל", "באושפיזא"] ∧
     (words.drop 6).take 4 = ["גבר", "פום", "דין", "חי"]) ∧
    (clues.map gloss = ["איש", "פה", "זה", "נא"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yose-b-asyan» = true ∧
     (words.drop 6).take 4 = ["גבר", "פום", "דין", "חי"] ∧
     (words.drop 10).take 4 = ["מה", "זו", "טובה", "יש"]) ∧
    (String.join (clues.map gloss) = "אישפהזהנא" ∧ String.join (clues.reverse.map gloss) ≠ "אישפהזהנא") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.InnkeeperWordPuzzle
