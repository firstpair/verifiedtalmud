import VerifiedTalmud.Catalog
/-! 68a:10. Rabbi Shimon uses the parallel attributed here to Rabbi Eliezer. In the comparison, being beyond three camps still leaves the eastern direction as an independent constraint. Compare the two descriptions in the baraita, retaining the common outer boundary. Model the presence of ashes in Rabbi Yosei’s description independently of direction, leaving the next discussion of their relationship open. -/
namespace Talmud.DirectionAndTheAshPlace
open Catalog

def words : List String := ["ורבנן", "היכא", "שריף", "להו", "כדתניא", "היכן", "נשרפין"]
def context68ap9 : List String := ["ור\"ש", "האי", "מחוץ", "למחנה", "מאי", "עביד", "ליה", "מיבעי", "ליה", "לכדתניא", "ר\"א", "אומר", "נאמר", "כאן", "מחוץ", "למחנה", "ונאמר", "להלן", "(במדבר", "יט,", "ג)", "מחוץ", "למחנה", "מה", "כאן", "חוץ", "לשלש", "מחנות", "אף", "להלן", "חוץ", "לג'", "מחנות", "ומה", "להלן", "במזרחה", "של", "ירושלים", "אף", "כאן", "במזרחה", "של", "ירושלים"]
def context68bp1 : List String := ["לצפונה", "של", "ירושלים", "וחוץ", "לשלש", "מחנות", "ר'", "יוסי", "אומר", "אבית", "הדשן", "נשרפין"]


def site (outside direction : Bool) := outside && direction

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((context68ap9.drop 0).take 1 = ["ור\"ש"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((context68ap9.drop 10).take 1 = ["ר\"א"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((context68bp1.drop 7).take 2 = ["יוסי", "אומר"]) else
  false

theorem outsideToTheEast (o e : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (context68ap9.drop 35).take 3 = ["במזרחה", "של", "ירושלים"] ∧
     (words.drop 0).take 4 = ["ורבנן", "היכא", "שריף", "להו"]) ∧
    (site o e ≠ o ↔ o = true ∧ e = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases e <;> decide

theorem northOrAshes (o n a : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (context68bp1.drop 0).take 6 = ["לצפונה", "של", "ירושלים", "וחוץ", "לשלש", "מחנות"] ∧
     (context68bp1.drop 9).take 3 = ["אבית", "הדשן", "נשרפין"] ∧
     (words.drop 4).take 3 = ["כדתניא", "היכן", "נשרפין"]) ∧
    (site o n ≠ site o a ↔ o = true ∧ n ≠ a) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases n <;> cases a <;> decide

end Talmud.DirectionAndTheAshPlace
