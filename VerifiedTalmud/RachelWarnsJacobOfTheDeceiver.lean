import VerifiedTalmud.Catalog
/-! 123a:18–19. Jacob was not her father’s brother but the son of his sister Rebecca. The function holds of a person and the parent through whom he is the nephew. The first flag says the bride is the younger sister, the second that the older one is unmarried. Laban would not marry off the younger before the older. -/
namespace Talmud.RachelWarnsJacobOfTheDeceiver
open Catalog

def paragraph18 : List String := ["ומאי", "צניעות", "היתה", "בה", "ברחל", "דכתיב", "(בראשית", "כט,", "יב)", "ויגד", "יעקב", "לרחל", "כי", "אחי", "אביה", "הוא", "וכי", "בן", "רבקה", "הוא", "והלא", "בן", "אחות", "אביה", "הוא", "אלא", "אמר", "לה", "מינסבת", "לי", "אמרה", "ליה", "אין", "מיהו", "אבא", "רמאה", "הוא", "ולא", "יכלת", "ליה"]
def paragraph19 : List String := ["אמר", "לה", "מאי", "רמאותיה", "אמרה", "ליה", "אית", "לי", "אחתא", "דקשישא", "מינאי", "ולא", "מנסבא", "לי", "מקמה", "אמר", "לה", "אחיו", "אני", "ברמאות", "[א\"ל]", "ומי", "שרי", "להו", "לצדיקי", "לסגויי", "ברמאותא", "אין", "(שמואל", "ב", "כב,", "כז)", "עם", "נבר", "תתבר", "ועם", "עקש", "תתפל", "מסר", "לה", "סימנין"]

def words : List String := paragraph18 ++ paragraph19
abbrev nephewVia (p q : Person) : Bool := decide (p = «jacob») && decide (q = «rebecca»)
abbrev mayMarry (younger olderUnmarried : Bool) : Bool := !(younger && olderUnmarried)

def inPassage (p : Person) : Bool :=
  if p = «jacob» then decide ((words.drop 10).take 1 = ["יעקב"]) else
  if p = «rachel» then decide ((words.drop 11).take 1 = ["לרחל"]) else
  if p = «rebecca» then decide ((words.drop 18).take 1 = ["רבקה"]) else
  false

theorem textualCase  :
    (inPassage «jacob» = true ∧
     inPassage «rachel» = true ∧
     inPassage «rebecca» = true ∧
     (words.drop 16).take 9 = ["וכי", "בן", "רבקה", "הוא", "והלא", "בן", "אחות", "אביה", "הוא"]) ∧
    (nephewVia «jacob» «rebecca» = true ∧ nephewVia «rebecca» «jacob» = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (y o : Bool) :
    (inPassage «jacob» = true ∧
     inPassage «rachel» = true ∧
     inPassage «rebecca» = true ∧
     (words.drop 46).take 9 = ["אית", "לי", "אחתא", "דקשישא", "מינאי", "ולא", "מנסבא", "לי", "מקמה"]) ∧
    (mayMarry y o = false ↔ y = true ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> cases o <;> decide

end Talmud.RachelWarnsJacobOfTheDeceiver
