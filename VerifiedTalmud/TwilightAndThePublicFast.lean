import VerifiedTalmud.Catalog
/-! 54b:5. If the Ninth of Av is classed as a public fast but Shmuel permits twilight, the assumption that all public fasts forbid twilight cannot stand with that classification. Rejecting universal prohibition does not by itself establish universal permission. A two-case example can defeat both universal claims at once. -/
namespace Talmud.TwilightAndThePublicFast
open Catalog

def words : List String := ["גמ׳", "אמר", "שמואל", "אין", "תענית", "ציבור", "בבבל", "אלא", "תשעה", "באב", "בלבד", "למימרא", "דסבר", "שמואל", "ט'", "באב", "בין", "השמשות", "שלו", "אסור", "והאמר", "שמואל", "תשעה", "באב", "בין", "השמשות", "שלו", "מותר", "וכי", "תימא", "קסבר", "שמואל", "כל", "תענית", "ציבור", "בין", "השמשות", "שלו", "מותר", "והאנן", "תנן", "אוכלין", "ושותין", "מבעוד", "יום", "למעוטי", "מאי", "לאו", "למעוטי", "בין", "השמשות", "לא", "למעוטי", "משחשיכה"]

def inference (classified allForbid : Bool) := classified && allForbid

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 2).take 1 = ["שמואל"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 3).take 8 = ["אין", "תענית", "ציבור", "בבבל", "אלא", "תשעה", "באב", "בלבד"] ∧
     (words.drop 20).take 8 = ["והאמר", "שמואל", "תשעה", "באב", "בין", "השמשות", "שלו", "מותר"]) ∧
    (inference true u = false ↔ u = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence  :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 28).take 11 = ["וכי", "תימא", "קסבר", "שמואל", "כל", "תענית", "ציבור", "בין", "השמשות", "שלו", "מותר"]) ∧
    (∃ forbidden : Bool → Bool, (¬ ∀ fast, forbidden fast = true) ∧ (¬ ∀ fast, forbidden fast = false)) := by
  refine ⟨by decide, ?_⟩
  exact ⟨id,fun h => Bool.false_ne_true (h false),fun h => Bool.false_ne_true (h true).symm⟩

end Talmud.TwilightAndThePublicFast
