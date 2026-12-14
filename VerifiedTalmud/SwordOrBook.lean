import VerifiedTalmud.Catalog
/-! 17b:9. The flags record being a robber and being a scholar, the two charges put to him. He argues that the charges cannot both be true and concludes that neither is. -/
namespace Talmud.SwordOrBook
open Catalog

def words : List String := ["אתיוהו", "לרבי", "אלעזר", "בן", "פרטא", "אמרו", "מ\"ט", "תנית", "ומ\"ט", "גנבת", "אמר", "להו", "אי", "סייפא", "לא", "ספרא", "ואי", "ספרא", "לא", "סייפא", "ומדהא", "ליתא", "הא", "נמי", "ליתא", "ומ\"ט", "קרו", "לך", "רבי", "רבן", "של", "תרסיים", "אני"]

abbrev consistent (sword book : Bool) := !(sword && book)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-parta» then decide ((words.drop 2).take 3 = ["אלעזר", "בן", "פרטא"]) else
  false

theorem textualCase (s b : Bool) :
    (inPassage «rabbi-elazar-b-parta» = true ∧
     (words.drop 12).take 8 = ["אי", "סייפא", "לא", "ספרא", "ואי", "ספרא", "לא", "סייפא"]) ∧
    (consistent s b = false ↔ s = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases b <;> decide

theorem consequence (s b : Bool) :
    (inPassage «rabbi-elazar-b-parta» = true ∧
     (words.drop 20).take 5 = ["ומדהא", "ליתא", "הא", "נמי", "ליתא"]) ∧
    (consistent s b = true → s = true → b = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases b <;> decide

end Talmud.SwordOrBook
