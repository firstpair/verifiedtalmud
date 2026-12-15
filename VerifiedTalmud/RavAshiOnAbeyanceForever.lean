import VerifiedTalmud.Catalog
/-! 36a:9. The first flag marks a doubt that will be resolved, the second that the resolution permits the meat. Rav Ashi reads abeyance as permanent: the uncertainty is never resolved, so eating is never allowed. The flags are as before. Since the doubt is never resolved, the meat is neither eaten nor burned, whatever the hidden truth. -/
namespace Talmud.RavAshiOnAbeyanceForever
open Catalog

def words : List String := ["רב", "אשי", "אמר", "תולין", "לעולם", "משמע", "ונתקנח", "לר'", "חייא", "ספוקי", "מספקא", "ליה", "אי", "ישנה", "לשחיטה", "מתחלה", "ועד", "סוף", "או", "אינה", "לשחיטה", "אלא", "בסוף", "ומאי", "תולין", "לא", "אוכלין", "ולא", "שורפין"]

abbrev mayEat (resolved permitted : Bool) : Bool := resolved && permitted
abbrev mayBurn (resolved permitted : Bool) : Bool := resolved && !permitted

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 0).take 6 = ["רב", "אשי", "אמר", "תולין", "לעולם", "משמע"]) ∧
    (mayEat false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 25).take 4 = ["לא", "אוכלין", "ולא", "שורפין"]) ∧
    (mayEat false p = false ∧ mayBurn false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.RavAshiOnAbeyanceForever
