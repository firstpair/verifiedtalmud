import VerifiedTalmud.Catalog
/-! 37a:3–4. The first flag marks blood that requires sprinkling, the second that it was poured instead, the third Rabbi Akiva’s view. The baraita rules that the priest has fulfilled the requirement. He holds like Rabbi Akiva, for whom sprinkling is not included in pouring nor pouring in sprinkling, so poured blood that required sprinkling is not valid. -/
namespace Talmud.PouringIsNotSprinkling
open Catalog

def paragraph3 : List String := ["ואכתי", "להכי", "הוא", "דאתא", "מיבעי", "ליה", "לכדתניא", "מנין", "לניתנין", "בזריקה", "שנתנן", "בשפיכה", "יצא", "ת\"ל", "ודם", "זבחיך", "ישפך"]
def paragraph4 : List String := ["סבר", "לה", "כר'", "עקיבא", "דאמר", "לא", "זריקה", "בכלל", "שפיכה", "ולא", "שפיכה", "בכלל", "זריקה"]

def words : List String := paragraph3 ++ paragraph4
abbrev validPlacement (sprinklingRequired pouredInstead followsAkiva : Bool) : Bool := !(sprinklingRequired && pouredInstead) || !followsAkiva

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 19).take 2 = ["כר'", "עקיבא"]) else
  false

theorem textualCase (s a : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 10).take 3 = ["שנתנן", "בשפיכה", "יצא"]) ∧
    (validPlacement true true false = true ∧ validPlacement s false a = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases a <;> decide

theorem consequence  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 22).take 8 = ["לא", "זריקה", "בכלל", "שפיכה", "ולא", "שפיכה", "בכלל", "זריקה"]) ∧
    (validPlacement true true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PouringIsNotSprinkling
