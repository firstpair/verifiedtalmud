import VerifiedTalmud.Catalog
/-! 73b:10. He smelled the dust and said eight parasangs; when they gave him dust again later he said three. Between the two tests they had covered five parasangs. The flag says the dust was switched to deceive him. He switched the dust but could not fool him: the Arab still read the true distance. -/
namespace Talmud.ArabWhoSmelledTheDust
open Catalog

def words : List String := ["ואמר", "רבה", "בר", "בר", "חנה", "זימנא", "חדא", "הוה", "קא", "אזלינן", "במדברא", "ואיתלוי", "בהדן", "ההוא", "טייעא", "דהוה", "שקיל", "עפרא", "ומורח", "ליה", "ואמר", "הא", "אורחא", "לדוכתא", "פלן", "והא", "אורחא", "לדוכתא", "פלן", "אמרי'", "ליה", "כמה", "מרחקינן", "ממיא", "ואמר", "לן", "הבו", "לי", "עפרא", "יהיבנן", "ליה", "ואמר", "לן", "תמני", "פרסי", "תנינן", "ויהבינן", "ליה", "אמר", "לן", "דמרחקינן", "תלתא", "פרסי", "אפכית", "ליה", "ולא", "יכילית", "ליה"]

abbrev arabReading (actual : Nat) (swapped : Bool) : Nat := actual

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 0).take 5 = ["ואמר", "רבה", "בר", "בר", "חנה"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 41).take 4 = ["ואמר", "לן", "תמני", "פרסי"]) ∧
    (arabReading 8 false = 8 ∧ 8 - arabReading 3 false = 5) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 53).take 5 = ["אפכית", "ליה", "ולא", "יכילית", "ליה"]) ∧
    (arabReading 3 true = 3 ∧ arabReading 3 true = arabReading 3 false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ArabWhoSmelledTheDust
