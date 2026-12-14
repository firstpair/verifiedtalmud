import VerifiedTalmud.Catalog
/-! 12a:10–13. The first flag marks Rabbi Eliezer’s view, the second a hybrid. Rabbi Eliezer allows redemption with a hybrid, so the question about a lamb resembling another species arises only for the Rabbis, who forbid the hybrid. The first flag marks a cow as mother, the second the appearance of a goat. The baraita follows the mother: the offspring of a cow is a calf whatever it looks like, and a calf does not redeem a firstborn donkey. -/
namespace Talmud.CalfInTheShapeOfAGoat
open Catalog

def paragraph10 : List String := ["איבעיא", "להו", "מהו", "לפדות", "בנדמה", "אליבא", "דרבי", "אליעזר", "לא", "תיבעי", "לך", "השתא", "בכלאים", "פרקינן", "בנדמה", "מיבעיא"]
def paragraph11 : List String := ["כי", "תיבעי", "לך", "אליבא", "דרבנן", "בכלאים", "הוא", "דלא", "פרקינן", "בנדמה", "פרקינן", "או", "דלמא", "ל\"ש"]
def paragraph12 : List String := ["ת\"ש", "פרה", "שילדה", "מין", "עז", "אין", "פודין", "הא", "רחל", "שילדה", "מין", "עז", "פודין", "מני", "אילימא", "ר'", "אליעזר", "הא", "בכלאים", "נמי", "פרקינן", "אלא", "לאו", "רבנן", "היא"]
def paragraph13 : List String := ["לא", "לעולם", "ר'", "אליעזר", "היא", "גופה", "קמ\"ל", "דפרה", "שילדה", "מין", "עז", "אין", "פודין", "לא", "תימא", "זיל", "אבתריה", "דידיה", "והאי", "עז", "מעליא", "הוא", "אלא", "זיל", "בתר", "אימיה", "והאי", "עגל", "הוא"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13
abbrev redeemable (eliezerView hybrid : Bool) := eliezerView || !hybrid
abbrev fitByMother (cowMother _goatLook : Bool) := !cowMother

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 6).take 2 = ["דרבי", "אליעזר"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 11).take 5 = ["השתא", "בכלאים", "פרקינן", "בנדמה", "מיבעיא"]) ∧
    (redeemable true true = true ∧ redeemable false true = false ∧ redeemable v false = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (l : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 77).take 7 = ["אלא", "זיל", "בתר", "אימיה", "והאי", "עגל", "הוא"]) ∧
    (fitByMother true true = false ∧ fitByMother true false = false ∧ fitByMother false l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.CalfInTheShapeOfAGoat
