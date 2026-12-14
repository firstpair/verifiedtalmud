import VerifiedTalmud.Catalog
/-! 23a:24–26. A holy mouth would not say that each litigant disqualifies the other’s witnesses; teach “his witness”, a single witness. The function counts the witnesses that may be disqualified. For money a single witness is disqualified by the Torah, while for an oath he is believed like two. The flag marks testimony for an oath. -/
namespace Talmud.DisqualifyingASingleWitness
open Catalog

def paragraph24 : List String := ["והא", "עדים", "כמומחין", "דמי", "ואמר", "ר\"מ", "זה", "פוסל", "עדיו", "של", "זה", "וזה", "פוסל", "עדיו", "של", "זה"]
def paragraph25 : List String := ["הא", "איתמר", "עלה", "אמר", "ריש", "לקיש", "פה", "קדוש", "יאמר", "דבר", "זה", "תני", "עדו"]
def paragraph26 : List String := ["עדו", "למאי", "אילימא", "לממון", "רחמנא", "פסליה", "אי", "לשבועה", "הימוני", "מהימן", "כבי", "תרי"]

def words : List String := paragraph24 ++ paragraph25 ++ paragraph26
abbrev canDisqualify (witnesses : Nat) : Bool := witnesses == 1
abbrev enoughWitnesses (witnesses : Nat) (forOath : Bool) : Bool := if forOath then decide (1 ≤ witnesses) else decide (2 ≤ witnesses)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 5).take 1 = ["ר\"מ"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 20).take 2 = ["ריש", "לקיש"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 22).take 7 = ["פה", "קדוש", "יאמר", "דבר", "זה", "תני", "עדו"]) ∧
    (canDisqualify 1 = true ∧ canDisqualify 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 35).take 6 = ["אי", "לשבועה", "הימוני", "מהימן", "כבי", "תרי"]) ∧
    (enoughWitnesses 1 true = true ∧ enoughWitnesses 1 false = false ∧ enoughWitnesses 2 b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.DisqualifyingASingleWitness
