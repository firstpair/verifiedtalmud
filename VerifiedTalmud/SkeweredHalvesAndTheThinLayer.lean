import VerifiedTalmud.Catalog
/-! 124b:18–21. The first flag marks a single olive-bulk carried at once; the second marks halves joined by a thin layer of flesh. Halves joined only by a skewer are neither. The mishna speaks of halves joined by a thin layer of flesh on the hide, which counts as carried together. -/
namespace Talmud.SkeweredHalvesAndTheThinLayer
open Catalog

def paragraph18 : List String := ["אמר", "עולא", "שני", "חצאי", "זיתים", "שתחבן", "בקיסם", "אפי'", "מוליך", "ומביא", "כל", "היום", "כולו", "טהור"]
def paragraph19 : List String := ["מ\"ט", "כתיב", "(ויקרא", "יא,", "כה)", "ונשא", "וקרינן", "נושא", "בעינן", "נושא", "והוא", "דנישא", "בבת", "אחת"]
def paragraph20 : List String := ["תנן", "היו", "עליו", "שני", "חצאי", "זיתים", "מטמאין", "במשא", "ולא", "במגע", "דברי", "ר'", "ישמעאל", "אמאי", "והא", "לאו", "נישא", "הוא"]
def paragraph21 : List String := ["א\"ר", "פפא", "במרודד"]

def words : List String := paragraph18 ++ paragraph19 ++ paragraph20 ++ paragraph21
abbrev impureByCarrying (onePiece thinLayer : Bool) := onePiece || thinLayer

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 1).take 1 = ["עולא"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 40).take 1 = ["ישמעאל"]) else
  if p = «rav-pappa» then decide ((words.drop 47).take 1 = ["פפא"]) else
  false

theorem textualCase  :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 8).take 6 = ["מוליך", "ומביא", "כל", "היום", "כולו", "טהור"]) ∧
    (impureByCarrying false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 48).take 1 = ["במרודד"]) ∧
    (impureByCarrying false true = true ∧ impureByCarrying true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SkeweredHalvesAndTheThinLayer
