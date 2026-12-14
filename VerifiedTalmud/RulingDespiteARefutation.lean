import VerifiedTalmud.Catalog
/-! 23b:22–23. The first flag marks a conclusive refutation from a baraita, the second Rava’s explicit ruling. Without such a ruling a refuted view is not followed. Although a baraita refutes Shmuel, Rava rules in accordance with him. -/
namespace Talmud.RulingDespiteARefutation
open Catalog

def paragraph22 : List String := ["תיובתא", "דשמואל", "תיובתא"]
def paragraph23 : List String := ["אמר", "רבא", "אע\"ג", "דתניא", "תיובתא", "דשמואל", "הלכתא", "כוותיה", "מ\"ט"]

def words : List String := paragraph22 ++ paragraph23
abbrev halakhaFollows (refuted ravaRuling : Bool) := !refuted || ravaRuling

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 1).take 1 = ["דשמואל"]) else
  if p = «rava» then decide ((words.drop 4).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rava» = true ∧
     (words.drop 0).take 3 = ["תיובתא", "דשמואל", "תיובתא"]) ∧
    (halakhaFollows true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rava» = true ∧
     (words.drop 5).take 6 = ["אע\"ג", "דתניא", "תיובתא", "דשמואל", "הלכתא", "כוותיה"]) ∧
    (halakhaFollows true true = true ∧ halakhaFollows false r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.RulingDespiteARefutation
