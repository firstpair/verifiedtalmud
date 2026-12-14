import VerifiedTalmud.Catalog
/-! 73b:8–9. Three are believed immediately: about a foundling, a midwife, and a woman who exempts her companions. The first flag is a listed case; the second that the testimony is given at once. It is the case just stated, where the parents are believed about the child’s lineage before he is taken up from the market; a case not on the list does not gain this credibility. -/
namespace Talmud.ThreeBelievedAtOnce
open Catalog

def paragraph8 : List String := ["אמר", "רב", "חסדא", "שלשה", "נאמנים", "לאלתר", "אלו", "הן", "אסופי", "חיה", "ופוטרת", "חברותיה"]
def paragraph9 : List String := ["אסופי", "הא", "דאמרן"]

def words : List String := paragraph8 ++ paragraph9
abbrev credible (listed immediate : Bool) := listed && immediate

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 0).take 3 = ["אמר", "רב", "חסדא"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 3).take 9 = ["שלשה", "נאמנים", "לאלתר", "אלו", "הן", "אסופי", "חיה", "ופוטרת", "חברותיה"]) ∧
    (credible true i = i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (l : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 12).take 3 = ["אסופי", "הא", "דאמרן"]) ∧
    (credible l true = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.ThreeBelievedAtOnce
