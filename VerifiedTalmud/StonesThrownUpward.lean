import VerifiedTalmud.Catalog
/-! 35a:12. The flags record taking stones and throwing them upward. The reading joins both acts. Either missing act suffices. The model does not decide whether the plain sense of the verse about stoning the two men also stands. -/
namespace Talmud.StonesThrownUpward
open Catalog

def words : List String := ["ויאמרו", "כל", "העדה", "לרגום", "אותם", "באבנים", "וכתיב", "(במדבר", "יד,", "י)", "וכבוד", "ה'", "נראה", "באהל", "מועד", "אמר", "רבי", "חייא", "בר", "אבא", "מלמד", "שנטלו", "אבנים", "וזרקום", "כלפי", "מעלה"]

abbrev aimedUp (took threw : Bool) := took && threw

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 17).take 1 = ["חייא"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 20).take 6 = ["מלמד", "שנטלו", "אבנים", "וזרקום", "כלפי", "מעלה"]) ∧
    (aimedUp a b = true ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 3).take 3 = ["לרגום", "אותם", "באבנים"] ∧
     (words.drop 12).take 3 = ["נראה", "באהל", "מועד"]) ∧
    (aimedUp a b = false ↔ a = false ∨ b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.StonesThrownUpward
