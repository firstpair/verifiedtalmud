import VerifiedTalmud.Catalog
/-! 3a:1–3. For the paired forms under discussion the open form goes inside a word and the closed form at its end. A rule survives either through uninterrupted transmission or through recovery after forgetting. Both paths require prior existence. -/
namespace Talmud.RestoringTheFinalLetterForms
open Catalog

def paragraph1 : List String := ["בנס", "היו", "עומדין"]
def paragraph2 : List String := ["אין", "מהוה", "הוו", "ולא", "הוו", "ידעי", "הי", "באמצע", "תיבה", "והי", "בסוף", "תיבה", "ואתו", "צופים", "ותקינו", "פתוחין", "באמצע", "תיבה", "וסתומין", "בסוף", "תיבה"]
def paragraph3 : List String := ["סוף", "סוף", "אלה", "המצות", "שאין", "נביא", "עתיד", "לחדש", "דבר", "מעתה", "אלא", "שכחום", "וחזרו", "ויסדום"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev form326 (finalPosition : Bool) := if finalPosition then "closed" else "open"
abbrev restored326 (original lost : Bool) := (original && !lost) || (original && lost)

theorem textualCase  :
    ((words.drop 18).take 6 = ["פתוחין", "באמצע", "תיבה", "וסתומין", "בסוף", "תיבה"]) ∧
    (form326 false = "open" ∧ form326 true = "closed") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (o l : Bool) :
    ((words.drop 28).take 10 = ["שאין", "נביא", "עתיד", "לחדש", "דבר", "מעתה", "אלא", "שכחום", "וחזרו", "ויסדום"]) ∧
    (restored326 o l = o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases l <;> decide

end Talmud.RestoringTheFinalLetterForms
