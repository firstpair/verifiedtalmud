import VerifiedTalmud.Catalog
/-! 20b:5–6. The first flag says the tallow was cooked, the second that one follows Naḥum the Mede. The first tanna forbids tallow; Naḥum permits it, cooked, as the mishna continues. The first flag says the material is plain wood, the second that it is the fiber under the cedar bark. A branch is mere wood; lekhesh is the fiber, which burns poorly. -/
namespace Talmud.NahumTheMedeLightsWithTallow
open Catalog

def paragraph5 : List String := ["מתני׳", "במה", "מדליקין", "ובמה", "אין", "מדליקין", "אין", "מדליקין", "לא", "בלכש", "ולא", "בחוסן", "ולא", "בכלך", "ולא", "בפתילת", "האידן", "ולא", "בפתילת", "המדבר", "ולא", "בירוקה", "שעל", "פני", "המים", "ולא", "בזפת", "ולא", "בשעוה", "ולא", "בשמן", "קיק", "ולא", "בשמן", "שריפה", "ולא", "באליה", "ולא", "בחלב", "נחום", "המדי", "אומר", "מדליקין", "בחלב", "מבושל", "וחכ\"א", "אחד", "מבושל", "ואחד", "שאינו", "מבושל", "אין", "מדליקין", "בו:"]
def paragraph6 : List String := ["גמ׳", "לכש", "שוכא", "דארזא", "שוכא", "דארזא", "עץ", "בעלמא", "הוא", "בעמרניתא", "דאית", "ביה:"]

def words : List String := paragraph5 ++ paragraph6
abbrev mayLightTallow (cooked nahumView : Bool) : Bool := cooked && nahumView
abbrev forbiddenWick (plainWood barkFiber : Bool) : Bool := barkFiber && !plainWood

def inPassage (p : Person) : Bool :=
  if p = «nahum-hamedi» then decide ((words.drop 39).take 2 = ["נחום", "המדי"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «nahum-hamedi» = true ∧
     (words.drop 37).take 6 = ["ולא", "בחלב", "נחום", "המדי", "אומר", "מדליקין"]) ∧
    (mayLightTallow a b = true ↔ (a = true ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence  :
    (inPassage «nahum-hamedi» = true ∧
     (words.drop 58).take 5 = ["שוכא", "דארזא", "עץ", "בעלמא", "הוא"]) ∧
    (forbiddenWick true false = false ∧ forbiddenWick false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NahumTheMedeLightsWithTallow
