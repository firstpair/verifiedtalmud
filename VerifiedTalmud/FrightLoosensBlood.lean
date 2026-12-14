import VerifiedTalmud.Catalog
/-! 20b:12. The first flag says she may begin to menstruate, the second that she may die there. Abaye gives the first reason, which suffices on its own. Kinds of fear are numbered: 0 trembling, 1 fear, 2 fright. Trembling stops blood, fear constricts, sudden fright releases; Rav reads Esther 4:4 as fright that brought on menstruation. -/
namespace Talmud.FrightLoosensBlood
open Catalog

def words : List String := ["אמר", "אביי", "שמא", "תפרוס", "נדה", "למימרא", "דבעיתותא", "מרפיא", "אין", "דכתיב", "(אסתר", "ד,", "ד)", "ותתחלחל", "המלכה", "מאד", "ואמר", "רב", "שפירסה", "נדה", "והא", "אנן", "תנן", "חרדה", "מסלקת", "דמים", "פחדא", "צמית", "ביעתותא", "מרפיא"]

abbrev removed (mayMenstruate mayDie : Bool) : Bool := mayMenstruate || mayDie
abbrev effect (kind : Nat) : String := if kind = 0 then "stops" else if kind = 1 then "constricts" else "releases"
abbrev differ (a b : Nat) : Bool := effect a != effect b

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 2 = ["אמר", "אביי"]) else
  if p = «rav» then decide ((words.drop 16).take 3 = ["ואמר", "רב", "שפירסה"]) else
  false

theorem textualCase (m d : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav» = true ∧
     (words.drop 0).take 5 = ["אמר", "אביי", "שמא", "תפרוס", "נדה"]) ∧
    (removed true d = true ∧ (removed m d = false ↔ m = false ∧ d = false)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases d <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «rav» = true ∧
     (words.drop 26).take 4 = ["פחדא", "צמית", "ביעתותא", "מרפיא"]) ∧
    (effect 0 = "stops" ∧ effect 2 = "releases" ∧ differ 1 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FrightLoosensBlood
