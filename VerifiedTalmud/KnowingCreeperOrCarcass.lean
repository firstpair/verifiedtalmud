import VerifiedTalmud.Catalog
/-! 18b:17–18. The first flag selects Rabbi Eliezer’s view, the second says the case is the sin offering for eating forbidden fat, where “his sin” means any sin. In the impurity case the extra words “a carcass of a creeping animal” show he must know which defiled him. Ulla and Rabbi Eliezer are named only in the preceding paragraph. Rabbi Akiva does not expound the verse this way, so on his view one need not know the source of the impurity. -/
namespace Talmud.KnowingCreeperOrCarcass
open Catalog

def paragraph17 : List String := ["ומשני", "התם", "אשר", "חטא", "והביא", "אמר", "רחמנא", "חטא", "כל", "שהוא", "הכא", "מכדי", "כתיב", "(ויקרא", "ה,", "ב)", "בכל", "דבר", "טמא", "או", "בנבלת", "שרץ", "טמא", "למה", "לי", "שמע", "מינה", "בעינן", "עד", "דידע", "אי", "בשרץ", "איטמי", "אי", "בנבלה", "איטמי"]
def paragraph18 : List String := ["ורבי", "עקיבא", "איידי"]

def words : List String := paragraph17 ++ paragraph18
abbrev mustKnowSource (eliezerView sinOfferingContext : Bool) : Bool := eliezerView && !sinOfferingContext

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 36).take 3 = ["ורבי", "עקיבא", "איידי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 7).take 3 = ["חטא", "כל", "שהוא"]) ∧
    (mustKnowSource true true = false ∧ mustKnowSource true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 36).take 3 = ["ורבי", "עקיבא", "איידי"]) ∧
    (mustKnowSource false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.KnowingCreeperOrCarcass
