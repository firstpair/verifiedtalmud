import VerifiedTalmud.Catalog
/-! 28a:1–2. The first answer: the Rabbis disagree with him, so nothing follows from his words however they are read. To break his teeth means to sue him in court, so no force is implied. -/
namespace Talmud.BreakHisTeethInCourt
open Catalog

def paragraph1 : List String := ["עמך", "בן", "בג", "בג", "יחידאה", "הוא", "ופליגי", "רבנן", "עליה"]
def paragraph2 : List String := ["רבי", "ינאי", "אמר", "מאי", "שבור", "את", "שיניו", "בדין"]

def words : List String := paragraph1 ++ paragraph2
abbrev provesSelfHelp (acceptedView literalForce : Bool) : Bool := acceptedView && literalForce

def inPassage (p : Person) : Bool :=
  if p = «yochanan-ben-bag-bag» then decide ((words.drop 1).take 4 = ["בן", "בג", "בג", "יחידאה"]) else
  if p = «rabbi-yannai» then decide ((words.drop 9).take 4 = ["רבי", "ינאי", "אמר", "מאי"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «yochanan-ben-bag-bag» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 1).take 8 = ["בן", "בג", "בג", "יחידאה", "הוא", "ופליגי", "רבנן", "עליה"]) ∧
    (provesSelfHelp false f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence  :
    (inPassage «yochanan-ben-bag-bag» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 12).take 5 = ["מאי", "שבור", "את", "שיניו", "בדין"]) ∧
    (provesSelfHelp true false = false ∧ provesSelfHelp true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BreakHisTeethInCourt
