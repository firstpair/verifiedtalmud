import VerifiedTalmud.Catalog
/-! 90a:9–11. A man cannot forbid what is not his; the first flag marks ownership. When he registers her for a share of his Paschal lamb, following Rabbi’s view that one may register others for money; the second flag marks that view. -/
namespace Talmud.HarlotsHireAndThePaschalShare
open Catalog

def paragraph9 : List String := ["ק\"ו", "למוקדשין", "מעתה", "מה", "עופות", "שאין", "המום", "פוסל", "בהן", "אתנן", "ומחיר", "חל", "עליהן", "מוקדשין", "שהמום", "פוסל", "בהן", "אינו", "דין", "שאתנן", "ומחיר", "חל", "עליהן", "ת\"ל", "לכל", "נדר", "פרט", "לנדור"]
def paragraph10 : List String := ["אלא", "טעמא", "דכתב", "רחמנא", "נדר", "הא", "לאו", "הכי", "הוה", "אמינא", "מוקדשים", "חל", "איסור", "אתנן", "עליהן", "והא", "אין", "אדם", "אוסר", "דבר", "שאינו", "שלו"]
def paragraph11 : List String := ["א\"ר", "אושעיא", "בממנה", "זונה", "על", "פסחו", "ורבי", "היא"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev forbiddenAsHire (owns excludedByVerse : Bool) := owns && !excludedByVerse
abbrev hireOnPaschal (registers rabbisView : Bool) := registers && rabbisView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-oshaya» then decide ((words.drop 51).take 3 = ["אושעיא", "בממנה", "זונה"]) else
  if p = «rabi» then decide ((words.drop 56).take 2 = ["ורבי", "היא"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «rabbi-oshaya» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 43).take 7 = ["והא", "אין", "אדם", "אוסר", "דבר", "שאינו", "שלו"]) ∧
    (forbiddenAsHire false x = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-oshaya» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 52).take 4 = ["בממנה", "זונה", "על", "פסחו"]) ∧
    (hireOnPaschal true r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.HarlotsHireAndThePaschalShare
