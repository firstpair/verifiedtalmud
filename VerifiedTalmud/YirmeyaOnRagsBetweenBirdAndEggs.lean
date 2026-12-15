import VerifiedTalmud.Catalog
/-! 140b:5–6. The flags mark that the mother rests on the eggs and that the rag interposes. If it interposes, she is not resting on them and need not be sent away. The flags mark that a dilemma was raised and that it was answered. The passage ends “let it stand”: none is answered. -/
namespace Talmud.YirmeyaOnRagsBetweenBirdAndEggs
open Catalog

def paragraph5 : List String := ["בעי", "ר'", "ירמיה", "מטלית", "מהו", "שתחוץ", "כנפים", "מהו", "שיחוצו"]
def paragraph6 : List String := ["ביצים", "מוזרות", "מהו", "שני", "סדרי", "ביצים", "זו", "על", "גב", "זו", "מהו", "זכר", "על", "גבי", "ביצים", "ונקבה", "על", "גבי", "זכר", "מהו", "תיקו"]

def words : List String := paragraph5 ++ paragraph6
abbrev mustSend (resting interposes : Bool) : Bool := resting && !interposes
abbrev resolved (raised answered : Bool) : Bool := raised && answered

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 2).take 1 = ["ירמיה"]) else
  false

theorem textualCase (r i : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 3).take 3 = ["מטלית", "מהו", "שתחוץ"]) ∧
    (mustSend r i = true → i = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases i <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 29).take 1 = ["תיקו"]) ∧
    (resolved d false = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.YirmeyaOnRagsBetweenBirdAndEggs
