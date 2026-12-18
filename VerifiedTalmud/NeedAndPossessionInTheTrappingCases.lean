import VerifiedTalmud.Catalog
/-! 107a:5. Use the first flag for the eight listed creatures and the second for other crawling creatures. Neither marks the already controlled animal or bird. Shmuel at 107a:6 attributes the injury ruling for the eight to Rabbi Yohanan ben Nuri. The final contrast isolates the already controlled animal or bird. -/
namespace Talmud.NeedAndPossessionInTheTrappingCases
open Catalog

def words : List String := ["מתני׳", "שמנה", "שרצים", "האמורים", "בתורה", "הצדן", "והחובל", "בהן", "חייב", "ושאר", "שקצים", "ורמשים", "החובל", "בהן", "פטור", "הצדן", "לצורך", "חייב", "שלא", "לצורך", "פטור", "חיה", "ועוף", "שברשותו", "הצדן", "פטור", "והחובל", "בהן", "חייב:"]

def context107ap6 : List String := ["גמ׳", "מדקתני", "החובל", "בהן", "חייב", "מכלל", "דאית", "להו", "עור", "מאן", "תנא", "אמר", "שמואל", "רבי", "יוחנן", "בן", "נורי", "היא", "דתנן", "רבי", "יוחנן", "בן", "נורי", "אומר", "שמנה", "שרצים", "יש", "להן", "עורות", "רבה", "בר", "רב", "הונא", "אמר", "רב", "אפילו", "תימא", "רבנן", "עד", "כאן", "לא", "פליגי", "רבנן", "עליה", "דרבי", "יוחנן", "בן", "נורי", "אלא", "לענין", "טומאה", "דכתיב", "(ויקרא", "יא,", "לא)", "אלה", "הטמאים", "לכם", "לרבות", "שעורותיהן", "כבשרן", "אבל", "לענין", "שבת", "אפילו", "רבנן", "מודו"]
abbrev trapping2020 (eight other need : Bool) := eight || (other && need)
abbrev injury2020 (eight other : Bool) := eight || !other
def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((context107ap6.drop 12).take 1 = ["שמואל"]) else
  if p = «rabbi-yohanan-b-nuri» then decide ((context107ap6.drop 13).take 4 = ["רבי", "יוחנן", "בן", "נורי"]) else
  false

theorem textualCase (e o : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yohanan-b-nuri» = true ∧
     (words.drop 9).take 12 = ["ושאר", "שקצים", "ורמשים", "החובל", "בהן", "פטור", "הצדן", "לצורך", "חייב", "שלא", "לצורך", "פטור"]) ∧
    (trapping2020 e o true ≠ trapping2020 e o false ↔ e = false ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases o <;> decide

theorem consequence (e o n : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yohanan-b-nuri» = true ∧
     (words.drop 21).take 8 = ["חיה", "ועוף", "שברשותו", "הצדן", "פטור", "והחובל", "בהן", "חייב:"]) ∧
    ((injury2020 e o && !trapping2020 e o n) = true ↔ e = false ∧ o = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases o <;> cases n <;> decide

end Talmud.NeedAndPossessionInTheTrappingCases
