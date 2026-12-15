import VerifiedTalmud.Catalog
/-! 38a:3–4. The input marks a Torah-law matter. Rabbi Oshaya rejects retroactive designation in Torah law but accepts it in rabbinic law. The first flag marks a choice made later, the second a rabbinic matter such as an eiruv. Mar Zutra taught that the halakha follows Rabbi Oshaya, so in a rabbinic matter the later choice stands. -/
namespace Talmud.OshayaRetroactiveInRabbinicLaw
open Catalog

def paragraph3 : List String := ["אלא", "לעולם", "לא", "תיפוך", "וכי", "לית", "ליה", "לרבי", "אושעיא", "ברירה", "בדאורייתא", "אבל", "בדרבנן", "אית", "ליה"]
def paragraph4 : List String := ["דרש", "מר", "זוטרא", "הלכה", "כרבי", "אושעיא"]

def words : List String := paragraph3 ++ paragraph4
abbrev retroactive (torahLaw : Bool) : Bool := !torahLaw
abbrev twoEruvinValid (choiceLater rabbinic : Bool) : Bool := !choiceLater || retroactive (!rabbinic)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-oshaya» then decide ((words.drop 7).take 2 = ["לרבי", "אושעיא"]) else
  if p = «mar-zutra» then decide ((words.drop 16).take 2 = ["מר", "זוטרא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-oshaya» = true ∧
     inPassage «mar-zutra» = true ∧
     (words.drop 4).take 11 = ["וכי", "לית", "ליה", "לרבי", "אושעיא", "ברירה", "בדאורייתא", "אבל", "בדרבנן", "אית", "ליה"]) ∧
    (retroactive true = false ∧ retroactive false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-oshaya» = true ∧
     inPassage «mar-zutra» = true ∧
     (words.drop 15).take 6 = ["דרש", "מר", "זוטרא", "הלכה", "כרבי", "אושעיא"]) ∧
    (twoEruvinValid c true = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.OshayaRetroactiveInRabbinicLaw
