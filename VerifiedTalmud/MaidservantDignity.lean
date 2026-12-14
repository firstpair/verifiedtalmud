import VerifiedTalmud.Catalog
/-! 47a:15–16. The flags record that the use is labor and that it shames the servant. Shmuel paid four zuz for the shame of his examination. True records assigning a fixed partner and false exchanging partners. Rav Sheshet’s different practice is not coded. -/
namespace Talmud.MaidservantDignity
open Catalog

def paragraph15 : List String := ["שמואל", "בדק", "באמתיה", "ויהב", "לה", "ד'", "זוזי", "דמי", "בושתה", "שמואל", "לטעמיה", "דאמר", "שמואל", "(ויקרא", "כה,", "מו)", "לעולם", "בהם", "תעבודו", "לעבודה", "נתתים", "ולא", "לבושה"]
def paragraph16 : List String := ["שמואל", "מייחד", "להן", "רב", "נחמן", "מחליף", "להן", "רב", "ששת", "מסר", "להן", "לערבי", "ואמר", "להן", "אזדהרו", "מישראל"]

def words : List String := paragraph15 ++ paragraph16
abbrev permittedUse (labor shame : Bool) := labor && !shame
abbrev assignsOne (p : Person) : Option Bool := if p = «shmuel-(amora)» then some true else if p = «rav-nachman-b-yaakov» then some false else none

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 1 = ["שמואל"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 27).take 1 = ["נחמן"]) else
  if p = «rav-sheshet» then decide ((words.drop 31).take 1 = ["ששת"]) else
  false

theorem textualCase (l s : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 19).take 4 = ["לעבודה", "נתתים", "ולא", "לבושה"]) ∧
    (permittedUse l s = true ↔ l = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases s <;> decide

theorem consequence  :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 23).take 7 = ["שמואל", "מייחד", "להן", "רב", "נחמן", "מחליף", "להן"]) ∧
    (assignsOne «shmuel-(amora)» = some true ∧ assignsOne «rav-nachman-b-yaakov» = some false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MaidservantDignity
