import VerifiedTalmud.Catalog
/-! 32a:1–2. The first flag marks a rabbinic law. The second selects Rav Sheshet’s view. He applies it to both kinds and brings the Mishnah about the omer as proof. -/
namespace Talmud.AgentPresumedToAct
open Catalog

def paragraph1 : List String := ["בשל", "סופרים", "חזקה", "שליח", "עושה", "שליחותו", "ורב", "ששת", "אמר", "אחד", "זה", "ואחד", "זה", "חזקה", "שליח", "עושה", "שליחותו"]
def paragraph2 : List String := ["א\"ר", "ששת", "מנא", "אמינא", "לה", "דתנן", "משקרב", "העומר", "הותר", "החדש", "מיד"]

def words : List String := paragraph1 ++ paragraph2
abbrev presumed (rabbinic sheshet : Bool) := rabbinic || sheshet

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 6).take 2 = ["ורב", "ששת"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 0).take 6 = ["בשל", "סופרים", "חזקה", "שליח", "עושה", "שליחותו"]) ∧
    (presumed r false = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 23).take 5 = ["משקרב", "העומר", "הותר", "החדש", "מיד"]) ∧
    (presumed r true = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.AgentPresumedToAct
