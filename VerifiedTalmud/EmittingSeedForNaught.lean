import VerifiedTalmud.Catalog
/-! 13a:17. The first flag marks holding the penis, the second the risk of emitting semen as a result. He must refrain because holding it may lead to emitting semen for naught. The first flag marks that the emission is for naught, the second that semen is emitted. Rabbi Yoḥanan says one who emits semen for naught is liable to death at the hand of Heaven, as with Onan (Genesis 38:10). -/
namespace Talmud.EmittingSeedForNaught
open Catalog

def words : List String := ["וכל", "כך", "למה", "מפני", "שמוציא", "שכבת", "זרע", "לבטלה", "דא\"ר", "יוחנן", "כל", "המוציא", "שכבת", "זרע", "לבטלה", "חייב", "מיתה", "שנאמר", "(בראשית", "לח,", "י)", "וירע", "בעיני", "ה'", "(את)", "אשר", "עשה", "וימת", "גם", "אותו"]

abbrev mustRefrain (holds risksEmission : Bool) : Bool := holds && risksEmission
abbrev liableDeath (inVain emits : Bool) : Bool := inVain && emits

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 9).take 1 = ["יוחנן"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 3).take 5 = ["מפני", "שמוציא", "שכבת", "זרע", "לבטלה"]) ∧
    (mustRefrain true r = r ∧ mustRefrain false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 10).take 7 = ["כל", "המוציא", "שכבת", "זרע", "לבטלה", "חייב", "מיתה"]) ∧
    (liableDeath true e = e ∧ liableDeath false e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.EmittingSeedForNaught
