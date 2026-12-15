import VerifiedTalmud.Catalog
/-! 24b:2–3. The first flag marks a birth fit for circumcision on the eighth day, the second a fetus with two backs and two spines. A shapeless body is not fit for circumcision, so there is no impurity of childbirth. The flags are as before. Rav tells the tanna to add one with two backs and two spines, which also cannot live to its circumcision. -/
namespace Talmud.ShapelessBodyAndTwoSpines
open Catalog

def paragraph2 : List String := ["תני", "תנא", "קמיה", "דרב", "המפלת", "בריית", "גוף", "שאינו", "חתוך", "ובריית", "ראש", "שאינו", "חתוך", "יכול", "תהא", "אמו", "טמאה", "לידה", "ת\"ל", "(ויקרא", "יב,", "ב)", "אשה", "כי", "תזריע", "וילדה", "זכר", "וגו'", "וביום", "השמיני", "ימול", "וגו'"]
def paragraph3 : List String := ["מי", "שראוי", "לברית", "שמנה", "יצאו", "אלו", "שאינן", "ראויין", "לברית", "שמנה", "א\"ל", "רב", "וסיים", "בה", "הכי", "ושיש", "לו", "שני", "גבין", "ושני", "שדראות"]

def words : List String := paragraph2 ++ paragraph3
abbrev birthImpurity (fitForCircumcision twoSpines : Bool) : Bool := fitForCircumcision && !twoSpines

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 2).take 2 = ["קמיה", "דרב"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 5).take 4 = ["בריית", "גוף", "שאינו", "חתוך"]) ∧
    (birthImpurity false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (f : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 49).take 4 = ["שני", "גבין", "ושני", "שדראות"]) ∧
    (birthImpurity f true = false ∧ birthImpurity true false = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.ShapelessBodyAndTwoSpines
