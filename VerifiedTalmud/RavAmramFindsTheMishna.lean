import VerifiedTalmud.Catalog
/-! 68a:8–9. The flags mark the statement being true and its being taught in a mishna. Rav Amram assumed a true dispute of this kind would be taught; he then searched and found it. The flags mark dough already leavened by permitted leaven, forbidden leaven sufficient to leaven, and Rabbi Shimon’s view. The first tanna forbids the dough; Rabbi Shimon permits it once it had already risen. Rabbi Shimon is not linked because the text abbreviates the name. -/
namespace Talmud.RavAmramFindsTheMishna
open Catalog

def paragraph8 : List String := ["אמר", "רב", "עמרם", "אפשר", "איתא", "להא", "דר'", "יוחנן", "ולא", "תניא", "לה", "במתניתין"]
def paragraph9 : List String := ["נפק", "דק", "ואשכח", "דתניא", "שאור", "של", "חולין", "שנפל", "לתוך", "העיסה", "ויש", "בו", "כדי", "להחמיץ", "והחמיצה", "ואח\"כ", "נפל", "שאור", "של", "תרומה", "או", "שאור", "של", "כלאי", "הכרם", "ויש", "בו", "כדי", "להחמיץ", "אסור", "ור\"ש", "מתיר"]

def words : List String := paragraph8 ++ paragraph9
abbrev expectsMishna (statementTrue taught : Bool) := !statementTrue || taught
abbrev forbiddenDough (alreadyLeavened forbiddenLeaven shimonView : Bool) := forbiddenLeaven && !(alreadyLeavened && shimonView)

def inPassage (p : Person) : Bool :=
  if p = «rav-amram» then decide ((words.drop 1).take 2 = ["רב", "עמרם"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav-amram» = true ∧
     (words.drop 8).take 4 = ["ולא", "תניא", "לה", "במתניתין"]) ∧
    (expectsMishna true false = false ∧ expectsMishna false t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (a s : Bool) :
    (inPassage «rav-amram» = true ∧
     (words.drop 37).take 5 = ["ויש", "בו", "כדי", "להחמיץ", "אסור"]) ∧
    (forbiddenDough true true false = true ∧ forbiddenDough true true true = false ∧ forbiddenDough a false s = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases s <;> decide

end Talmud.RavAmramFindsTheMishna
