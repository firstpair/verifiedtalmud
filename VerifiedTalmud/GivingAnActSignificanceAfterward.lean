import VerifiedTalmud.Catalog
/-! 24a:7. Rav Mari brings a condition about what was eaten earlier. Model the objection by allowing a known earlier event to be given special significance by the speaker. Time order matters only when that extra significance is needed and supplied. Compare the answer to Rav Mari with the contrasting case Rava supplies. For a nonstandard act the retrospective condition may hold while the unqualified prospective criterion fails. -/
namespace Talmud.GivingAnActSignificanceAfterward
open Catalog

def words : List String := ["הכי", "השתא", "התם", "כיון", "דמעיקרא", "אכל", "והדר", "אשתבע", "ליה"]
def context24ap6 : List String := ["אמר", "רב", "מרי", "אף", "אנן", "נמי", "תנינא", "קונם", "אשתי", "נהנית", "לי", "אם", "אכלתי", "היום", "ואכל", "נבילות", "וטריפות", "שקצים", "ורמשים", "הרי", "אשתו", "אסורה", "לו"]
def context24ap5 : List String := ["אלא", "כדרבא", "דאמר", "רבא", "שבועה", "שלא", "אוכל", "ואכל", "עפר", "פטור"]
def context24bp1 : List String := ["חשובי", "אחשביה", "אלא", "הכא", "מי", "אחשביה"]


def countsAsEating (ordinary known included : Bool) := ordinary || (known && included)

def inPassage (p : Person) : Bool :=
  if p = «rav-mari-b-rachel» then decide ((context24ap6.drop 0).take 3 = ["אמר", "רב", "מרי"]) else
  if p = «rava» then decide ((context24ap5.drop 2).take 2 = ["דאמר", "רבא"]) else
  false

theorem retrospectiveCondition (o i : Bool) :
    (inPassage «rav-mari-b-rachel» = true ∧
     (context24ap6.drop 11).take 3 = ["אם", "אכלתי", "היום"] ∧
     (words.drop 2).take 7 = ["התם", "כיון", "דמעיקרא", "אכל", "והדר", "אשתבע", "ליה"]) ∧
    (countsAsEating o true i ≠ countsAsEating o false i ↔ o = false ∧ i = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases i <;> decide

theorem prospectiveTest (i : Bool) :
    (inPassage «rav-mari-b-rachel» = true ∧
     inPassage «rava» = true ∧
     (context24bp1.drop 0).take 6 = ["חשובי", "אחשביה", "אלא", "הכא", "מי", "אחשביה"] ∧
     (words.drop 4).take 5 = ["דמעיקרא", "אכל", "והדר", "אשתבע", "ליה"]) ∧
    (countsAsEating false true i = true ∧ countsAsEating false false i = false ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.GivingAnActSignificanceAfterward
