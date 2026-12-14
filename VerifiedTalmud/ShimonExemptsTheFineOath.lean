import VerifiedTalmud.Catalog
/-! 42b:15–16. The first flag chooses Rabbi Shimon’s own view, the second that he already stood trial. Before trial he would not pay a fine on his own admission, so he is exempt on every view. Rabbi Shimon argued within the Rabbis’ position; in his own view the verse exempts him from the offering even after trial. -/
namespace Talmud.ShimonExemptsTheFineOath
open Catalog

def paragraph15 : List String := ["איתיביה", "ר\"ש", "פוטר", "שאינו", "משלם", "קנס", "על", "פי", "עצמו", "טעמא", "דלא", "עמד", "בדין", "הא", "עמד", "בדין", "דמשלם", "על", "פי", "עצמו", "קרבן", "שבועה", "נמי", "מיחייב"]
def paragraph16 : List String := ["רבי", "שמעון", "לדבריהם", "דרבנן", "קאמר", "להו", "לדידי", "אע\"ג", "דעמד", "בדין", "רחמנא", "פטריה", "מוכחש", "אלא", "לדידכו", "אודו", "לי", "מיהת", "היכא", "דלא", "עמד", "בדין", "דכי", "קא", "תבע", "קנסא", "קא", "תבע"]

def words : List String := paragraph15 ++ paragraph16
abbrev liableOffering (shimonOwnView stoodTrial : Bool) := !shimonOwnView && stoodTrial

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 24).take 3 = ["רבי", "שמעון", "לדבריהם"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 3).take 6 = ["שאינו", "משלם", "קנס", "על", "פי", "עצמו"]) ∧
    (liableOffering o false = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 32).take 5 = ["דעמד", "בדין", "רחמנא", "פטריה", "מוכחש"]) ∧
    (liableOffering true true = false ∧ liableOffering false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShimonExemptsTheFineOath
