import VerifiedTalmud.Catalog
/-! 41a:16–17. The first flag selects Rabbi Elazar’s view that once forbidden she stays forbidden, the second says she became forbidden after the levirate bond fell to him. The suggestion supposes the ban needs Rabbi Elazar. Rav Asi, Shmuel’s Babylonian colleague, is taken to be Rav Asi I; Rabbi Elazar, a Tanna, is left unnamed because several entries fit. The Rabbis disagree only where nothing forbade her after the fall; here she was forbidden after it, so she is barred whatever view is taken. -/
namespace Talmud.EvenTheRabbisAgreeAfterTheFall
open Catalog

def paragraph16 : List String := ["לימא", "שמואל", "ורב", "אסי", "דאמרי", "כר'", "אלעזר"]
def paragraph17 : List String := ["אפי'", "תימא", "כרבנן", "עד", "כאן", "לא", "קמיפלגי", "רבנן", "עליה", "דרבי", "אלעזר", "אלא", "משום", "דמנפילה", "ואילך", "לא", "מיתסר", "עלייהו", "אבל", "הכא", "דאיתסר", "אפילו", "רבנן", "מודו:"]

def words : List String := paragraph16 ++ paragraph17
abbrev barred (elazarView forbiddenAfterFall : Bool) := elazarView || forbiddenAfterFall

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 4 = ["לימא", "שמואל", "ורב", "אסי"]) else
  if p = «rav-assi» then decide ((words.drop 2).take 3 = ["ורב", "אסי", "דאמרי"]) else
  false

theorem textualCase (e a : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-assi» = true ∧
     (words.drop 0).take 7 = ["לימא", "שמואל", "ורב", "אסי", "דאמרי", "כר'", "אלעזר"]) ∧
    (barred e a = false ↔ e = false ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases a <;> decide

theorem consequence (e : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-assi» = true ∧
     (words.drop 25).take 5 = ["אבל", "הכא", "דאיתסר", "אפילו", "רבנן"]) ∧
    (barred e true = true ∧ barred false false = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.EvenTheRabbisAgreeAfterTheFall
