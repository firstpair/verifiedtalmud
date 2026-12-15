import VerifiedTalmud.Catalog
/-! 104b:1–3. Abaye’s proposed test requires an analogous underlying Torah prohibition nearby as well as the absence of a precaution. Hold the observed policy fixed. Compare a location lacking the parallel risk with the case where Abaye identifies a route to a Torah prohibition. -/
namespace Talmud.WhyTheChallaAnalogyNeedsACommonRisk
open Catalog

def paragraph1 : List String := ["נאכלת", "עם", "הזר", "על", "השלחן", "וניתנת", "לכל", "כהן", "שירצה"]
def paragraph2 : List String := ["אמר", "ליה", "אביי", "בשלמא", "אי", "אשמועינן", "חלת", "חוצה", "לארץ", "בארץ", "דאיכא", "למיגזר", "משום", "חלת", "הארץ", "דאורייתא", "ולא", "גזרינן", "איכא", "למשמע", "מינה"]
def paragraph3 : List String := ["אלא", "חו\"ל", "משום", "דליכא", "למיגזר", "הוא", "אבל", "הכא", "אי", "שרית", "ליה", "לאסוקי", "עוף", "וגבינה", "אתי", "לאסוקי", "בשר", "וגבינה", "ומיכל", "בשר", "בחלב", "דאורייתא"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev evidence (risk noDecree : Bool) := risk && noDecree

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 9).take 3 = ["אמר", "ליה", "אביי"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 5 = ["נאכלת", "עם", "הזר", "על", "השלחן"] ∧
     (words.drop 15).take 6 = ["חלת", "חוצה", "לארץ", "בארץ", "דאיכא", "למיגזר"] ∧
     (words.drop 25).take 5 = ["ולא", "גזרינן", "איכא", "למשמע", "מינה"]) ∧
    (evidence r true = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (n : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 32).take 4 = ["משום", "דליכא", "למיגזר", "הוא"] ∧
     (words.drop 44).take 8 = ["אתי", "לאסוקי", "בשר", "וגבינה", "ומיכל", "בשר", "בחלב", "דאורייתא"]) ∧
    (evidence false n = false ∧ evidence true n = n) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.WhyTheChallaAnalogyNeedsACommonRisk
