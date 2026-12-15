import VerifiedTalmud.Catalog
/-! 12a:6. Compare the first occurrences within the quoted verse. The second flag marks the purposive reading. Both readings keep the order of words. -/
namespace Talmud.PouringAndAnointingInAaronsVerse
open Catalog

def words : List String := ["מ\"ט", "דמאן", "דאמר", "יציקה", "עדיפא", "דכתיב", "(ויקרא", "ח,", "יב)", "ויצוק", "משמן", "המשחה", "על", "ראש", "אהרן", "וימשח", "אותו", "לקדשו", "ומאן", "דאמר", "משיחה", "עדיפא", "מ\"ט", "קסבר", "שכן", "אתה", "מוצא", "אצל", "כלי", "שרת", "והכתיב", "ויצוק", "ובסוף", "וימשח", "הכי", "קאמר", "מאי", "טעם", "ויצוק", "משום", "דוימשח"]

abbrev order58 := words.idxOf "ויצוק" < words.idxOf "וימשח"
abbrev reading58 (purpose : Bool) := (decide order58,purpose)

def inPassage (p : Person) : Bool :=
  if p = «aaron» then decide ((words.drop 14).take 1 = ["אהרן"]) else
  false

theorem textualCase  :
    (inPassage «aaron» = true ∧
     (words.drop 9).take 9 = ["ויצוק", "משמן", "המשחה", "על", "ראש", "אהרן", "וימשח", "אותו", "לקדשו"]) ∧
    (order58 ∧ words.idxOf "וימשח" < words.length) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «aaron» = true ∧
     (words.drop 30).take 4 = ["והכתיב", "ויצוק", "ובסוף", "וימשח"] ∧
     (words.drop 36).take 5 = ["מאי", "טעם", "ויצוק", "משום", "דוימשח"]) ∧
    ((reading58 false).1 = (reading58 true).1 ∧ reading58 false ≠ reading58 true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PouringAndAnointingInAaronsVerse
