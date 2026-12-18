import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 107a:6. Samuel identifies Rabbi Yohanan ben Nuri, while Rav allows the Rabbis as well by distinguishing impurity from Sabbath law.
MODEL: Compare Samuel’s identification read exclusively with Rav’s broader proposal. For the Rabbis let i mark disagreement over impurity and s mark Sabbath agreement. The switch e imports the former dispute into Sabbath classification as a hypothesis.
-/
namespace Talmud.SkinDomainDistinction
open Catalog

def test (v w : Person) (i s e : Prop) := v=«shmuel-(amora)» ∧ w=«rav» ∧ (s ∧ (e → ¬i))

def attribution6 : List String := ["גמ׳", "מדקתני", "החובל", "בהן", "חייב", "מכלל", "דאית", "להו", "עור", "מאן", "תנא", "אמר", "שמואל", "רבי", "יוחנן", "בן", "נורי", "היא", "דתנן", "רבי", "יוחנן", "בן", "נורי", "אומר", "שמנה", "שרצים", "יש", "להן", "עורות", "רבה", "בר", "רב", "הונא", "אמר", "רב", "אפילו", "תימא", "רבנן", "עד", "כאן", "לא", "פליגי", "רבנן", "עליה", "דרבי", "יוחנן", "בן", "נורי", "אלא", "לענין", "טומאה", "דכתיב", "(ויקרא", "יא,", "לא)", "אלה", "הטמאים", "לכם", "לרבות", "שעורותיהן", "כבשרן", "אבל", "לענין", "שבת", "אפילו", "רבנן", "מודו"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yohanan-b-nuri» then decide ((attribution6.drop 13).take 5 = ["רבי", "יוחנן", "בן", "נורי", "היא"]) else
  if p = «rabbah-b-rav-huna» then decide ((attribution6.drop 29).take 4 = ["רבה", "בר", "רב", "הונא"]) else
  false

theorem criterion (i s : Prop) :
    (participant «rabbi-yohanan-b-nuri» = true ∧
     participant «rabbah-b-rav-huna» = true) ∧
    (test «shmuel-(amora)» «rav» i s False ∧ ¬test «shmuel-(amora)» «rav» i s True ↔ i ∧ s) := by
  refine ⟨by decide, ?_⟩
  simp [test,«shmuel-(amora)»,«rav»] at * <;> grind

theorem boundary (i e : Prop) (q : test «shmuel-(amora)» «rav» i True e) (h : i) :
    (participant «rabbi-yohanan-b-nuri» = true ∧
     participant «rabbah-b-rav-huna» = true) ∧
    (¬e ∧ test «shmuel-(amora)» «rav» False True e) := by
  refine ⟨by decide, ?_⟩
  simp [test,«shmuel-(amora)»,«rav»] at * <;> grind

end Talmud.SkinDomainDistinction
