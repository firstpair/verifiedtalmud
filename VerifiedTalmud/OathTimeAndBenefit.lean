import VerifiedTalmud.Catalog
/-! 26a:2. Keep Rabbi Yishmael’s temporal condition fixed and compare scope before and after removing the subject restriction. Test only the two dimensions mentioned here. A necessary temporal condition alone does not imply liability. -/
namespace Talmud.OathTimeAndBenefit
open Catalog

def words : List String := ["ר'", "ישמעאל", "אומר", "אינו", "חייב", "אלא", "על", "העתיד", "לבא:", "ת\"ר", "(ויקרא", "ה,", "ד)", "להרע", "או", "להיטיב", "אין", "לי", "אלא", "דברים", "שיש", "בהן", "הרעה", "והטבה", "שאין", "בהן", "הרעה", "והטבה", "מנין", "תלמוד", "לומר", "(ויקרא", "ה,", "ד)", "או", "נפש", "כי", "תשבע", "לבטא", "בשפתים"]

abbrev narrow (future benefit harm : Bool) := future && (benefit || harm)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 1).take 1 = ["ישמעאל"]) else
  false

theorem textualCase (f b h : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 19).take 5 = ["דברים", "שיש", "בהן", "הרעה", "והטבה"] ∧
     (words.drop 24).take 4 = ["שאין", "בהן", "הרעה", "והטבה"]) ∧
    (narrow f b h ≠ f ↔ f = true ∧ b = false ∧ h = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases b <;> cases h <;> decide

theorem consequence (f b h : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 3).take 6 = ["אינו", "חייב", "אלא", "על", "העתיד", "לבא:"]) ∧
    (narrow f b h = narrow f h b ∧ narrow false b h = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases b <;> cases h <;> decide

end Talmud.OathTimeAndBenefit
