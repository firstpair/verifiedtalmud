import VerifiedTalmud.Catalog
/-! 6b:14–17. The baraita, in accordance with Rav Sheshet’s ruling though not his reason, excludes a woman with witnesses overseas, one whose merit suspended the water, and one about whom weavers gossip by moonlight. The flags mark these three cases. Where the weavers talk of her infidelity, she is not cleared, whatever the other two flags. -/
namespace Talmud.NotWhereSheHasWitnessesOverseas
open Catalog

def paragraph14 : List String := ["תניא", "כוותיה", "דרב", "ששת", "ולאו", "מטעמיה"]
def paragraph15 : List String := ["טהורה", "ולא", "שיש", "לה", "עדים", "במדינת", "הים"]
def paragraph16 : List String := ["וטהורה", "ולא", "שתלתה", "לה", "זכות"]
def paragraph17 : List String := ["היא", "ולא", "שישאו", "ויתנו", "בה", "מוזרות", "בלבנה"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17
abbrev cleared (overseas merit gossip : Bool) : Bool := !overseas && !merit && !gossip

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 1).take 3 = ["כוותיה", "דרב", "ששת"]) else
  false

theorem textualCase  :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 6).take 7 = ["טהורה", "ולא", "שיש", "לה", "עדים", "במדינת", "הים"]) ∧
    (cleared false false false = true ∧ cleared true false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (o m : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 18).take 7 = ["היא", "ולא", "שישאו", "ויתנו", "בה", "מוזרות", "בלבנה"]) ∧
    (cleared o m true = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases m <;> decide

end Talmud.NotWhereSheHasWitnessesOverseas
