import VerifiedTalmud.Catalog
/-! 97b:2–3. First flag: it absorbed from the sin offering; second: the part is meat (not sinews, bones, horns or hooves). Only the absorbing meat is cut away. First flag: the sin offering is fit; second: the food is eaten by the stricter of the two rules. If the offering is unfit the food is unfit; if fit it is eaten by the stricter rule. -/
namespace Talmud.CutAwayWhatAbsorbed
open Catalog

def paragraph2 : List String := ["יכול", "נגע", "במקצת", "חתיכה", "יהא", "כולו", "פסול", "ת\"ל", "יגע", "הנוגע", "פסול", "הא", "כיצד", "חותך", "את", "מקום", "שבלע", "בבשרה", "ולא", "בגידין", "ולא", "בעצמות", "ולא", "בקרנים", "ולא", "בטלפים"]
def paragraph3 : List String := ["יקדש", "להיות", "כמוה", "הא", "כיצד", "אם", "פסולה", "היא", "תפסל", "[ואם]", "כשרה", "היא", "תאכל", "כחמור", "שבה"]

def words : List String := paragraph2 ++ paragraph3
abbrev mustCut (absorbed meat : Bool) : Bool := absorbed && meat
abbrev status (sacredFit : Bool) (eatenStrictly : Bool) : Bool := sacredFit && eatenStrictly

theorem textualCase (m : Bool) :
    ((words.drop 13).take 9 = ["חותך", "את", "מקום", "שבלע", "בבשרה", "ולא", "בגידין", "ולא", "בעצמות"]) ∧
    (mustCut true true = true ∧ mustCut true false = false ∧ mustCut false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (e : Bool) :
    ((words.drop 31).take 10 = ["אם", "פסולה", "היא", "תפסל", "[ואם]", "כשרה", "היא", "תאכל", "כחמור", "שבה"]) ∧
    (status true true = true ∧ status false e = false ∧ status true false = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.CutAwayWhatAbsorbed
