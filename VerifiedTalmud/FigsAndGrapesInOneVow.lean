import VerifiedTalmud.Catalog
/-! 87a:9–10. The first flag marks annulment for the figs, the second for the grapes. The vow is not annulled until the husband annuls the grapes too. Rabbi Yishmael’s baraita: upholding part of the vow upholds all of it. The first flag marks upholding the figs, the second the grapes. -/
namespace Talmud.FigsAndGrapesInOneVow
open Catalog

def paragraph9 : List String := ["מתני׳", "אמרה", "קונם", "תאנים", "וענבים", "אלו", "שאני", "טועמת", "קיים", "לתאנים", "כולו", "קיים", "הפר", "לתאנים", "אינו", "מופר", "עד", "שיפר", "אף", "לענבים", "אמרה", "קונם", "תאנה", "שאני", "טועמת", "וענבה", "שאני", "טועמת", "הרי", "אלו", "שני", "נדרים"]
def paragraph10 : List String := ["גמ׳", "מני", "מתניתין", "רבי", "ישמעאל", "דתניא", "(במדבר", "ל,", "יד)", "אישה", "יקימנו", "ואישה", "יפרנו", "אמרה", "קונם", "תאנים", "וענבים", "אלו", "שאני", "טועמת", "קיים", "לתאנים", "כולו", "קיים"]

def words : List String := paragraph9 ++ paragraph10
abbrev annulled (figs grapes : Bool) : Bool := figs && grapes
abbrev upheld (figs grapes : Bool) : Bool := figs || grapes

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 35).take 2 = ["רבי", "ישמעאל"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 14).take 6 = ["אינו", "מופר", "עד", "שיפר", "אף", "לענבים"]) ∧
    (annulled f false = false ∧ annulled true true = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (g : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 41).take 4 = ["אישה", "יקימנו", "ואישה", "יפרנו"]) ∧
    (upheld true g = true ∧ upheld false false = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.FigsAndGrapesInOneVow
