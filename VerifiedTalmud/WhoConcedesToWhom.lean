import VerifiedTalmud.Catalog
/-! 91a:8–9. Number the matters: 0 the marriage contract, 1 her finds and earnings, 2 intercourse, the main prohibition. Rabbi Shimon penalizes none of them; Rabbi Elazar penalizes intercourse but not money. Rabbi Shimon is taken to be Rabbi Shimon bar Yoḥai and Rabbi Elazar to be Rabbi Elazar ben Shammua, the Tannaim of the mishna. With the same numbering: he penalizes what applies while she lives with him (finds and earnings, intercourse) but not the marriage contract, which she takes when she leaves; the other two do not penalize the contract either. -/
namespace Talmud.WhoConcedesToWhom
open Catalog

def paragraph8 : List String := ["ר'", "שמעון", "מודי", "ליה", "לר'", "אלעזר", "דמה", "ביאה", "דעיקר", "איסורא", "לא", "קניס", "וכ\"ש", "מציאתה", "ומעשה", "ידיה", "דממונא", "הוא", "ור'", "אלעזר", "לא", "מודי", "ליה", "לר'", "שמעון", "מציאתה", "ומעשה", "ידיה", "דממונא", "הוא", "לא", "קניס", "אבל", "ביאה", "דאיסורא", "הוא", "קניס"]
def paragraph9 : List String := ["ותרוייהו", "מודו", "ליה", "לר'", "יוסי", "הני", "דיתבא", "תותיה", "לא", "קניס", "וכל", "שכן", "כתובה", "דלמשקל", "ומיפק", "קאי", "ורבי", "יוסי", "לא", "מודי", "להו", "כתובה", "דלמשקל", "ומיפק", "הוא", "דלא", "קניס", "אבל", "הני", "דיתבא", "תותיה", "קניס"]

def words : List String := paragraph8 ++ paragraph9
abbrev threshold (p : Person) : Nat := if p = «rabbi-yose-b-chalafta» then 1 else if p = «rabbi-elazar-b-shamua» then 2 else 3
abbrev penalized (p : Person) (matter : Nat) : Bool := decide (matter ≥ threshold p)

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 0).take 3 = ["ר'", "שמעון", "מודי"]) else
  if p = «rabbi-elazar-b-shamua» then decide ((words.drop 4).take 3 = ["לר'", "אלעזר", "דמה"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 40).take 3 = ["לר'", "יוסי", "הני"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-elazar-b-shamua» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 0).take 12 = ["ר'", "שמעון", "מודי", "ליה", "לר'", "אלעזר", "דמה", "ביאה", "דעיקר", "איסורא", "לא", "קניס"]) ∧
    (penalized «shimon-bar-yochai» 2 = false ∧ penalized «rabbi-elazar-b-shamua» 2 = true ∧ penalized «rabbi-elazar-b-shamua» 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-elazar-b-shamua» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 37).take 10 = ["ותרוייהו", "מודו", "ליה", "לר'", "יוסי", "הני", "דיתבא", "תותיה", "לא", "קניס"]) ∧
    (penalized «rabbi-yose-b-chalafta» 0 = false ∧ penalized «rabbi-yose-b-chalafta» 1 = true ∧ penalized «rabbi-elazar-b-shamua» 0 = false ∧ penalized «shimon-bar-yochai» 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhoConcedesToWhom
