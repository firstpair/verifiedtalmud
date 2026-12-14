import VerifiedTalmud.Catalog
/-! 33b:8–9. The flag records that the holder denied the claim. Shmuel’s case of one who comes with an authorization is reconciled on this basis. The flag records that the other passage concerns monetary claims only. -/
namespace Talmud.AuthorizationAndMonetaryClaim
open Catalog

def paragraph8 : List String := ["אמר", "שמואל", "בבא", "בהרשאה", "והאמרי", "נהרדעי", "לא", "כתבינן", "אורכתא", "אמטלטלי", "ה\"מ", "היכא", "דכפריה", "אבל", "לא", "כפריה", "כתבינן"]
def paragraph9 : List String := ["ת\"ר", "מנין", "שאין", "הכתוב", "מדבר", "אלא", "בתביעת", "ממון", "ר'", "אליעזר", "אומר", "נאמר", "כאן", "(ויקרא", "ה,", "א)", "אואין", "ונאמר", "להלן", "(ויקרא", "ה,", "כא)", "אואין", "מה", "להלן", "אינו", "מדבר", "אלא", "בתביעת", "ממון", "אף", "כאן", "אינו", "מדבר", "אלא", "בתביעת", "ממון"]

def words : List String := paragraph8 ++ paragraph9
abbrev written (denied : Bool) := !denied
abbrev monetaryHere (monetaryThere : Bool) := monetaryThere

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 2 = ["אמר", "שמואל"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 26).take 2 = ["אליעזר", "אומר"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 11).take 6 = ["היכא", "דכפריה", "אבל", "לא", "כפריה", "כתבינן"]) ∧
    (written d = true ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (t : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 40).take 14 = ["מה", "להלן", "אינו", "מדבר", "אלא", "בתביעת", "ממון", "אף", "כאן", "אינו", "מדבר", "אלא", "בתביעת", "ממון"]) ∧
    (monetaryHere t = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.AuthorizationAndMonetaryClaim
