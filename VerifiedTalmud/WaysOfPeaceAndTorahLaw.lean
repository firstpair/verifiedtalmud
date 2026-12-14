import VerifiedTalmud.Catalog
/-! 59b:10–11. Rav Yosef answers: it is Torah law and also for the ways of peace. The first flag is Torah law; the second the ways of peace. The whole Torah is for the ways of peace, since “all her paths are peace”; so the ruling stands only on the ways of peace when there is no Torah law. -/
namespace Talmud.WaysOfPeaceAndTorahLaw
open Catalog

def paragraph10 : List String := ["א\"ל", "אביי", "לרב", "יוסף", "מפני", "דרכי", "שלום", "דאורייתא", "היא", "א\"ל", "דאורייתא", "ומפני", "דרכי", "שלום"]
def paragraph11 : List String := ["כל", "התורה", "כולה", "נמי", "מפני", "דרכי", "שלום", "היא", "דכתיב", "(משלי", "ג,", "יז)", "דרכיה", "דרכי", "נועם", "וכל", "נתיבותיה", "שלום"]

def words : List String := paragraph10 ++ paragraph11
abbrev priestFirst (torahLaw waysOfPeace : Bool) := torahLaw || waysOfPeace

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 2 = ["א\"ל", "אביי"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 2).take 3 = ["לרב", "יוסף", "מפני"]) else
  false

theorem textualCase (w t : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 10).take 4 = ["דאורייתא", "ומפני", "דרכי", "שלום"]) ∧
    (priestFirst true w = true ∧ priestFirst t true = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases t <;> decide

theorem consequence (p : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 14).take 8 = ["כל", "התורה", "כולה", "נמי", "מפני", "דרכי", "שלום", "היא"]) ∧
    (priestFirst false p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.WaysOfPeaceAndTorahLaw
