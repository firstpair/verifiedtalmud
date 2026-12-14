import VerifiedTalmud.Catalog
/-! 24b:3–4. Count the faces on one image. Abaye limits the prohibition to four together. A true flag marks a human face. This teaching is the objection raised against Abaye’s formulation. -/
namespace Talmud.FourFacesTogether
open Catalog

def paragraph3 : List String := ["ושמשין", "שאי", "אפשר", "לעשות", "כמותן", "מי", "שרי", "והתניא", "(שמות", "כ,", "יט)", "לא", "תעשון", "אתי", "לא", "תעשון", "כדמות", "שמשיי", "המשמשין", "לפני", "במרום", "אמר", "אביי", "לא", "אסרה", "תורה", "אלא", "דמות", "ארבעה", "פנים", "בהדי", "הדדי"]
def paragraph4 : List String := ["אלא", "מעתה", "פרצוף", "אדם", "לחודיה", "תשתרי", "אלמה", "תניא", "כל", "הפרצופות", "מותרין", "חוץ", "מפרצוף", "אדם", "א\"ר", "הונא", "בריה", "דרב", "אידי", "מפרקיה", "דאביי", "שמיעא", "לי", "לא", "תעשון", "אתי", "לא", "תעשון", "אותי"]

def words : List String := paragraph3 ++ paragraph4
abbrev permitted (human : Bool) := !human

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 21).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase (f : Nat) :
    (inPassage «abaye» = true ∧
     (words.drop 27).take 5 = ["דמות", "ארבעה", "פנים", "בהדי", "הדדי"]) ∧
    (f < 4 → f ≠ 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (h : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 40).take 6 = ["כל", "הפרצופות", "מותרין", "חוץ", "מפרצוף", "אדם"]) ∧
    (permitted h = false ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.FourFacesTogether
