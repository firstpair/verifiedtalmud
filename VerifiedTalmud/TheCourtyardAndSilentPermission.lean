import VerifiedTalmud.Catalog
/-! 48b:13–15. First record the ox owner’s liability for damage caused, then the courtyard owner’s liability for injury to the ox. Express terms override either default. The first inference assigns custody to the courtyard owner. Test it against the reverse inference suggested by the final clause, without deciding the dispute. -/
namespace Talmud.TheCourtyardAndSilentPermission
open Catalog

def paragraph13 : List String := ["הא", "גופא", "קשיא", "אמרת", "כנוס", "שורך", "ושמרו", "הזיק", "חייב", "הוזק", "פטור"]
def paragraph14 : List String := ["טעמא", "דא\"ל", "שמרו", "דחייב", "בעל", "השור", "ופטור", "בעל", "חצר", "הא", "סתמא", "חייב", "בעל", "חצר", "ופטור", "בעל", "השור", "דבסתמא", "מקבל", "עליה", "נטירותא"]
def paragraph15 : List String := ["אימא", "סיפא", "כנוס", "שורך", "ואני", "אשמרנו", "הוזק", "חייב", "הזיק", "פטור"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev liability (yardGuards : Bool) := (!yardGuards,yardGuards)
abbrev guards (defaultYard : Bool) (terms : Option Bool) := terms.getD defaultYard

theorem textualCase (d : Bool) :
    ((words.drop 4).take 7 = ["כנוס", "שורך", "ושמרו", "הזיק", "חייב", "הוזק", "פטור"] ∧
     (words.drop 34).take 8 = ["כנוס", "שורך", "ואני", "אשמרנו", "הוזק", "חייב", "הזיק", "פטור"]) ∧
    (liability (guards d (some false)) = (true,false) ∧ liability (guards d (some true)) = (false,true)) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (t : Option Bool) :
    ((words.drop 20).take 8 = ["הא", "סתמא", "חייב", "בעל", "חצר", "ופטור", "בעל", "השור"] ∧
     (words.drop 32).take 2 = ["אימא", "סיפא"]) ∧
    (liability (guards true t) ≠ liability (guards false t) ↔ t = none) := by
  refine ⟨by decide, ?_⟩
  cases t <;> simp [guards,liability]

end Talmud.TheCourtyardAndSilentPermission
