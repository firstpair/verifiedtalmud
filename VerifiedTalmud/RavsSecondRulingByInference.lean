import VerifiedTalmud.Catalog
/-! 37a:4–5. The first flag marks a ruling Rav stated explicitly, the second one his students inferred from another ruling. The Gemara asks why Rav would state two identical rulings; a ruling counts as his once it is inferred, whether or not he said it. The flags are as before. One ruling was stated explicitly and the other was reported in his name by inference from it; a ruling neither stated nor inferred is not his. -/
namespace Talmud.RavsSecondRulingByInference
open Catalog

def paragraph4 : List String := ["תפשוט", "מהא", "דהך", "קמייתא", "משמיה", "דשמואל", "איתמר", "דאי", "משמיה", "דרב", "תרתי", "למה", "לי"]
def paragraph5 : List String := ["חדא", "מכלל", "דחבירתה", "איתמר:"]

def words : List String := paragraph4 ++ paragraph5
abbrev attributedToRav (explicit inferred : Bool) : Bool := explicit || inferred

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 5).take 1 = ["דשמואל"]) else
  if p = «rav» then decide ((words.drop 9).take 1 = ["דרב"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     (words.drop 7).take 6 = ["דאי", "משמיה", "דרב", "תרתי", "למה", "לי"]) ∧
    (attributedToRav e true = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (i : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     (words.drop 13).take 3 = ["חדא", "מכלל", "דחבירתה"]) ∧
    (attributedToRav false i = i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.RavsSecondRulingByInference
