import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.SuspensionPartition
open Catalog
set_option autoImplicit false

def allowed (p : Person) (n a : Nat) := p=«rabbi-shimon-shezuri» ∧ (0<n ∧ a=n)

def attribution7 : List String := ["אהייא", "אילימא", "אהא", "ר\"ש", "שזורי", "אומר", "כל", "השם", "כולו", "תולין", "מקצתו", "אין", "תולין", "והא", "איתמר", "עלה", "אמר", "רב", "חננאל", "אמר", "רב", "הלכה", "תולין", "את", "השם", "ורבה", "בר", "בר", "חנה", "אמר", "רב", "יצחק", "בר", "שמואל", "הלכה", "מוחק", "וכותב"]

def participant (p : Person) : Bool :=
  if p = «rav-chananel» then decide ((attribution7.drop 17).take 2 = ["רב", "חננאל"]) else
  if p = «rav» then decide ((attribution7.drop 19).take 3 = ["אמר", "רב", "הלכה"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((attribution7.drop 25).take 4 = ["ורבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yitzhak-bar-shmuel-menachot» then decide ((attribution7.drop 31).take 3 = ["יצחק", "בר", "שמואל"]) else
  false

theorem whole (n a b : Nat) (h : allowed «rabbi-shimon-shezuri» n (a+b)) (x : 0<a) (y : 0<b) : (participant «rav-chananel» = true ∧
     participant «rav» = true ∧
     participant «rabbah-bar-bar-chanah» = true ∧
     participant «rabbi-yitzhak-bar-shmuel-menachot» = true) ∧
    (¬allowed «rabbi-shimon-shezuri» n a ∧ ¬allowed «rabbi-shimon-shezuri» n b) := by
  refine ⟨by decide, ?_⟩
  unfold allowed at *
  grind

theorem unique (n a b : Nat) (h : allowed «rabbi-shimon-shezuri» n a) (k : allowed «rabbi-shimon-shezuri» n b) : (participant «rav-chananel» = true ∧
     participant «rav» = true ∧
     participant «rabbah-bar-bar-chanah» = true ∧
     participant «rabbi-yitzhak-bar-shmuel-menachot» = true) ∧
    (a=b ∧ ¬allowed «rabbi-shimon-shezuri» n (a+b)) := by
  refine ⟨by decide, ?_⟩
  unfold allowed at *
  grind

end Talmud.SuspensionPartition
