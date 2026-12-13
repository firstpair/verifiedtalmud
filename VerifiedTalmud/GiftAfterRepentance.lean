import VerifiedTalmud.Catalog
/-! 7b:7. The two alternatives in Rava’s argument concerning a positive commandment. -/
namespace Talmud.GiftAfterRepentance
open Catalog

def words : List String := ["ואמר", "רבא", "עולה", "דורון", "היא", "היכי", "דמי", "אי", "דליכא", "תשובה", "(משלי", "כא,", "כז)", "זבח", "רשעים", "תועבה", "ואי", "דאיכא", "תשובה", "התניא", "עבר", "על", "מצות", "עשה", "ושב", "לא", "זז", "משם", "עד", "שמוחלים", "לו", "אלא", "ש\"מ", "דורון", "הוא"]

def needed (p : Person) (repent accepted forgiven : Prop) :=
  p = «rava» ∧ (¬ repent → ¬ accepted) ∧ (repent → forgiven)
theorem exhaustion {r a f : Prop} (h : needed «rava» r a f) : ¬ (a ∧ ¬ f) := by
  intro g
  by_cases e : r
  · exact g.2 (h.2.2 e)
  · exact h.2.1 e g.1
theorem alternatives {r a f : Prop} (h : needed «rava» r a f) (ha : a) : r ∧ f := by
  have hr : r := Classical.byContradiction (fun e => h.2.1 e ha)
  exact ⟨hr,h.2.2 hr⟩
theorem frame : words[3]? = some "דורון" ∧ words[33]? = words[3]? ∧
    words[9]? = words[18]? ∧ needed «rava» True True True := by
  exact ⟨by decide,by decide,by decide,by simp [needed]⟩

end Talmud.GiftAfterRepentance
