import VerifiedTalmud.Catalog
/-! 26a:14–15. The flags mark that he was unaware and that circumstances forced him. One forced is excluded by “a man with an oath”, and one acting knowingly by “hidden”. The flags mark forgetting the oath and forgetting which object it forbade. He is liable for forgetting the oath, not for forgetting the object. -/
namespace Talmud.ForgottenOathNotForgottenObject
open Catalog

def paragraph14 : List String := ["ת\"ר", "(ויקרא", "ה,", "ד)", "האדם", "בשבועה", "פרט", "לאנוס", "ונעלם", "פרט", "למזיד"]
def paragraph15 : List String := ["ממנו", "שנתעלמה", "ממנו", "שבועה", "יכול", "שנתעלמה", "ממנו", "חפץ", "ת\"ל", "בשבועה", "ונעלם", "על", "העלם", "שבועה", "הוא", "חייב", "ואינו", "חייב", "על", "העלם", "חפץ:"]

def words : List String := paragraph14 ++ paragraph15
abbrev liable (unaware forced : Bool) : Bool := unaware && !forced
abbrev liableFor (oathForgotten objectForgotten : Bool) : Bool := oathForgotten && !objectForgotten

theorem textualCase  :
    ((words.drop 6).take 5 = ["פרט", "לאנוס", "ונעלם", "פרט", "למזיד"]) ∧
    (liable true true = false ∧ liable false false = false ∧ liable true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 22).take 10 = ["על", "העלם", "שבועה", "הוא", "חייב", "ואינו", "חייב", "על", "העלם", "חפץ:"]) ∧
    (liableFor true false = true ∧ liableFor false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ForgottenOathNotForgottenObject
