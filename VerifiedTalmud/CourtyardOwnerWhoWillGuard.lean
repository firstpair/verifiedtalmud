import VerifiedTalmud.Catalog
/-! 48b:18. On Rabbi Elazar’s view the clauses contradict each other, so two tannaim taught them; Rava holds the whole is the Rabbis. The first flag marks the ox owner told to guard, the second the courtyard owner who said “I will guard it”. The courtyard owner is liable only when he undertook the guarding. -/
namespace Talmud.CourtyardOwnerWhoWillGuard
open Catalog

def words : List String := ["א\"ר", "אלעזר", "תברא", "מי", "ששנה", "זו", "לא", "שנה", "זו", "רבא", "אמר", "כולה", "רבנן", "היא", "איידי", "דנסיב", "רישא", "שמרו", "תנא", "סיפא", "ואני", "אשמרנו"]

abbrev yardLiable (oxOwnerToldGuard yardOwnerUndertook : Bool) : Bool := yardOwnerUndertook && !oxOwnerToldGuard
abbrev tannaim (elazarView : Bool) : Nat := if elazarView then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 1).take 2 = ["אלעזר", "תברא"]) else
  if p = «rava» then decide ((words.drop 9).take 2 = ["רבא", "אמר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rava» = true ∧
     (words.drop 3).take 6 = ["מי", "ששנה", "זו", "לא", "שנה", "זו"]) ∧
    (tannaim true = 2 ∧ tannaim false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rava» = true ∧
     (words.drop 18).take 4 = ["תנא", "סיפא", "ואני", "אשמרנו"]) ∧
    (yardLiable false true = true ∧ yardLiable true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CourtyardOwnerWhoWillGuard
