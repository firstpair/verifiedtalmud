import VerifiedTalmud.Catalog
/-! 43b:4. The first flag marks that she was freed, the second that she was betrothed again after that. While she is a Canaanite maidservant betrothed to a Hebrew slave, there is no death penalty. Rabbi Yishmael is the Tanna Rabbi Yishmael ben Elisha. Death applies only if she was freed and then betrothed again; freedom alone does not make her prior betrothal capital. -/
namespace Talmud.MaidservantFreedAndBetrothedAgain
open Catalog

def words : List String := ["א\"ל", "אביי", "ולתנא", "דבי", "ר'", "ישמעאל", "דאמר", "בשפחה", "כנענית", "המאורסת", "לעבד", "עברי", "הכי", "נמי", "דכי", "חופשה", "יומתו", "אלא", "מאי", "אית", "לך", "למימר", "שחופשה", "וחזרה", "ונתקדשה", "הכא", "נמי", "שחופשה", "וחזרה", "ונתקדשה"]

abbrev capital (freed rebetrothed : Bool) : Bool := freed && rebetrothed

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 4).take 2 = ["ר'", "ישמעאל"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 7).take 5 = ["בשפחה", "כנענית", "המאורסת", "לעבד", "עברי"]) ∧
    (capital false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 22).take 3 = ["שחופשה", "וחזרה", "ונתקדשה"]) ∧
    (capital true r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.MaidservantFreedAndBetrothedAgain
