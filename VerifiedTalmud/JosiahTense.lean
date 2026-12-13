import VerifiedTalmud.Catalog
import VerifiedTalmud.JosiahProphecy
/-! 30b:11–12. The genealogy is an explicit premise. Distinguish Manasseh king of Judah from Joseph’s son in the earlier example. -/
namespace Talmud.JosiahTense
open Catalog

def words : List String := ["הנה", "בן", "נולד", "לבית", "דוד", "יאשיהו", "שמו", "הכי", "נמי", "דהוה", "והא", "עדיין", "מנשה", "לא", "בא"]

open JosiahProphecy
theorem shared : words.take 7 = passage.take 7 ∧
    (words.take 7).filterMap identify = [«king-david»,«josiah»] ∧
    (words.drop 7).filterMap identify = [«menasseh-(king-of-judah)»] := by decide
def after (p : Person) (event manasseh birthDate : Nat) :=
  p = «josiah» ∧ event < manasseh ∧ manasseh < birthDate
theorem future (t m j : Nat) (h : after «josiah» t m j) : ¬ j ≤ t := by
  obtain ⟨_,a,b⟩ := h
  omega
theorem notUniform (t m j : Nat) (h : after «josiah» t m j) (prior : Nat) (hp : prior ≤ t) :
    ¬ ∃ meaning : Prop, (meaning ↔ prior ≤ t) ∧ (meaning ↔ j ≤ t) := by
  rintro ⟨_,a,b⟩
  exact future t m j h (b.mp (a.mpr hp))

end Talmud.JosiahTense
