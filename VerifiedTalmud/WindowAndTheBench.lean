import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 59a:9–10. The first flag marks that the court coerces against conduct characteristic of Sodom, the second that the neighbour can be seen from a bench set under the window. On the first suggestion the neighbour may protest only where there is no coercion or he suffers some harm. Everyone agrees there is coercion, but a bench lets the builder see in, so this is real harm and the neighbour may protest: the ruling follows Rabbi Il’a. The case came before Rabbi Ammi, who sent it on. -/
namespace Talmud.WindowAndTheBench
open Catalog

def paragraph9 : List String := ["לימא", "בכופין", "על", "מדת", "סדום", "קא", "מיפלגי", "דמר", "סבר", "כופין", "ומר", "סבר", "אין", "כופין"]
def paragraph10 : List String := ["לא", "דכולי", "עלמא", "כופין", "ושאני", "הכא", "דאמר", "ליה", "זימנין", "דמותבת", "שרשיפא", "תותך", "וקיימת", "וקא", "חזית", "ההוא", "דאתא", "לקמיה", "דר'", "אמי", "שדריה", "לקמיה", "דרבי", "אבא", "בר", "ממל", "אמר", "ליה", "עביד", "ליה", "כרבי", "אילעא"]

def words : List String := paragraph9 ++ paragraph10
abbrev mayProtest (coerceSodom benchView : Bool) := !coerceSodom || benchView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 32).take 2 = ["דר'", "אמי"]) else
  if p = «rebbi-abba-b-rebbi-mamal» then decide ((words.drop 36).take 4 = ["דרבי", "אבא", "בר", "ממל"]) else
  if p = «rabbi-ilaa» then decide ((words.drop 44).take 2 = ["כרבי", "אילעא"]) else
  false

theorem textualCase (c b : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rebbi-abba-b-rebbi-mamal» = true ∧
     inPassage «rabbi-ilaa» = true ∧
     (words.drop 7).take 7 = ["דמר", "סבר", "כופין", "ומר", "סבר", "אין", "כופין"]) ∧
    (mayProtest c b = false ↔ (c = true ∧ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases b <;> decide

theorem consequence  :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rebbi-abba-b-rebbi-mamal» = true ∧
     inPassage «rabbi-ilaa» = true ∧
     (words.drop 42).take 4 = ["עביד", "ליה", "כרבי", "אילעא"]) ∧
    (mayProtest true true = true ∧ mayProtest true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WindowAndTheBench
