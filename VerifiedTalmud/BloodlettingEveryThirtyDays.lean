import VerifiedTalmud.Catalog
/-! 129b:3–4. The year is taken as twelve months of thirty days, a modeling assumption. Days are numbered from Sunday as 1. The flag marks one who relies on the merit of his ancestors, who may also use Monday and Thursday. -/
namespace Talmud.BloodlettingEveryThirtyDays
open Catalog

def paragraph3 : List String := ["אמר", "שמואל", "פורסא", "דדמא", "כל", "תלתין", "יומין", "ובין", "הפרקים", "ימעט", "ובין", "הפרקים", "יחזור", "וימעט"]
def paragraph4 : List String := ["ואמר", "שמואל", "פורסא", "דדמא", "חד", "בשבתא", "ארבעה", "ומעלי", "שבתא", "אבל", "שני", "וחמישי", "לא", "דאמר", "מר", "מי", "שיש", "לו", "זכות", "אבות", "יקיז", "דם", "בשני", "ובחמישי", "שב\"ד", "של", "מעלה", "ושל", "מטה", "שוין", "כאחד"]

def words : List String := paragraph3 ++ paragraph4
abbrev letsPerYear (interval : Nat) : Nat := 360 / interval
abbrev goodDay (d : Nat) (merit : Bool) : Bool := d = 1 || d = 4 || d = 6 || (merit && (d = 2 || d = 5))

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 1).take 1 = ["שמואל"]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 2).take 5 = ["פורסא", "דדמא", "כל", "תלתין", "יומין"]) ∧
    (letsPerYear 30 = 12) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 18).take 9 = ["חד", "בשבתא", "ארבעה", "ומעלי", "שבתא", "אבל", "שני", "וחמישי", "לא"] ∧
     (words.drop 29).take 9 = ["מי", "שיש", "לו", "זכות", "אבות", "יקיז", "דם", "בשני", "ובחמישי"]) ∧
    (goodDay 1 false = true ∧ goodDay 4 false = true ∧ goodDay 6 false = true ∧ goodDay 2 false = false ∧ goodDay 5 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BloodlettingEveryThirtyDays
