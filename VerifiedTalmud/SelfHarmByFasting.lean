import VerifiedTalmud.Catalog
/-! 91b:2–3. Kinds: 0 a benefit, 1 harm by fasting, 2 wounding. As benefit is optional, so is harm, and an optional act can be sworn. Shmuel explains it as sitting in a fast, not wounding oneself, which one may not do. -/
namespace Talmud.SelfHarmByFasting
open Catalog

def paragraph2 : List String := ["ואין", "אדם", "רשאי", "לחבל", "בעצמו", "והתניא", "יכול", "נשבע", "להרע", "בעצמו", "ולא", "הרע", "יהא", "פטור", "ת\"ל", "(ויקרא", "ה,", "ד)", "להרע", "או", "להטיב", "מה", "הטבה", "רשות", "אף", "הרעה", "רשות", "אביא", "נשבע", "להרע", "בעצמו", "ולא", "הרע"]
def paragraph3 : List String := ["אמר", "שמואל", "באשב", "בתענית"]

def words : List String := paragraph2 ++ paragraph3
abbrev oathBinds (optional : Bool) (kind : Nat) : Bool := optional && decide (kind < 2)

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 34).take 1 = ["שמואל"]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 21).take 6 = ["מה", "הטבה", "רשות", "אף", "הרעה", "רשות"]) ∧
    (oathBinds true 0 = true ∧ oathBinds true 1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 35).take 2 = ["באשב", "בתענית"]) ∧
    (oathBinds true 1 = true ∧ oathBinds true 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SelfHarmByFasting
