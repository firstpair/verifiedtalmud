import VerifiedTalmud.Catalog
/-! 66b:5–6. The first flag marks stolen bedding, the second that the thief transformed it. “His bedding”, not stolen bedding: bedding stolen as it is does not become the zav’s own. Wool made into bedding is changed by an act, which everyone agrees acquires it, so it is his bedding; the baraita must mean bedding stolen as is. -/
namespace Talmud.StolenBeddingIsNotHisBedding
open Catalog

def paragraph5 : List String := ["אמר", "ליה", "רבא", "וליטעמיך", "הא", "דתניא", "(ויקרא", "טו,", "ה)", "משכבו", "ולא", "הגזול"]
def paragraph6 : List String := ["ה\"ד", "אילימא", "דגזל", "עמרא", "ועבדיה", "משכב", "מי", "איכא", "למ\"ד", "שינוי", "מעשה", "לא", "קני", "אלא", "מאי", "אית", "לך", "למימר", "דגזל", "משכב", "דחבריה", "ה\"נ", "דגזל", "קרבן", "דחבריה:"]

def words : List String := paragraph5 ++ paragraph6
abbrev isHisBedding (stolen transformed : Bool) : Bool := !stolen || transformed
abbrev objector : Person := «rava»

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 9).take 3 = ["משכבו", "ולא", "הגזול"]) ∧
    (objector = «rava» ∧ isHisBedding true false = false ∧ isHisBedding false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 14).take 4 = ["דגזל", "עמרא", "ועבדיה", "משכב"]) ∧
    (isHisBedding true true = true ∧ isHisBedding true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StolenBeddingIsNotHisBedding
