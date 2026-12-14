import VerifiedTalmud.Catalog
/-! 73b:2–3. First fruits are juxtaposed with second tithe, which a mourner may not eat. The first flag is second tithe itself; the second follows Rabbi Shimon, taken to be Rabbi Shimon bar Yoḥai. The Torah calls first fruits “teruma”, and teruma is permitted to a mourner. -/
namespace Talmud.FirstFruitsForAMourner
open Catalog

def paragraph2 : List String := ["ואסורין", "לאונן", "ור\"ש", "מתיר", "מנא", "להו", "דכתיב", "(דברים", "יב,", "יז)", "לא", "תוכל", "לאכול", "בשעריך", "מעשר", "דגנך", "ותירושך", "ויצהרך", "וגו'", "ותרומת", "ידך", "ואמר", "מר", "תרומת", "ידך", "אלו", "בכורים", "ואיתקש", "בכורים", "למעשר", "מה", "מעשר", "אסור", "לאונן", "אף", "בכורים", "אסור", "לאונן"]
def paragraph3 : List String := ["ור\"ש", "תרומה", "קרינהו", "רחמנא", "מה", "תרומה", "מותרת", "לאונן", "אף", "בכורים", "מותר", "לאונן"]

def words : List String := paragraph2 ++ paragraph3
abbrev forbiddenToOnen (isTithe shimonView : Bool) := isTithe || !shimonView

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 2).take 2 = ["ור\"ש", "מתיר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 30).take 8 = ["מה", "מעשר", "אסור", "לאונן", "אף", "בכורים", "אסור", "לאונן"]) ∧
    (forbiddenToOnen false false = true ∧ forbiddenToOnen true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (t : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 42).take 8 = ["מה", "תרומה", "מותרת", "לאונן", "אף", "בכורים", "מותר", "לאונן"]) ∧
    (forbiddenToOnen false true = false ∧ forbiddenToOnen t true = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.FirstFruitsForAMourner
