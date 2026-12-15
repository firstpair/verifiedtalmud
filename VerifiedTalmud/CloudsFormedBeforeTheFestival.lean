import VerifiedTalmud.Catalog
/-! 45b:18–20. The clouds had formed on the eve of the Festival. The first flag is that the clouds formed before; the second that the remaining doubt is rabbinic. A doubt in a rabbinic law is ruled leniently. The first flag is that the clouds formed before; the second that the doubt is rabbinic. -/
namespace Talmud.CloudsFormedBeforeTheFestival
open Catalog

def paragraph18 : List String := ["אמר", "ר'", "יצחק", "הכא", "בעבים", "שנתקשרו", "מערב", "יום", "טוב", "עסקינן"]
def paragraph19 : List String := ["ודילמא", "הנך", "אזלי", "והנך", "אחריני", "נינהו", "דאית", "להו", "סימנא", "בגוייהו"]
def paragraph20 : List String := ["ואיבעית", "אימא", "הוי", "ספק", "דדבריהם", "וספק", "דדבריהם", "להקל"]

def words : List String := paragraph18 ++ paragraph19 ++ paragraph20
abbrev rainPermitted (formedBefore rabbinicDoubt : Bool) : Bool := formedBefore || rabbinicDoubt

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 1).take 2 = ["ר'", "יצחק"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 4).take 5 = ["בעבים", "שנתקשרו", "מערב", "יום", "טוב"]) ∧
    (rainPermitted true d = true ∧ rainPermitted false false = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 25).take 3 = ["וספק", "דדבריהם", "להקל"]) ∧
    (rainPermitted f true = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.CloudsFormedBeforeTheFestival
