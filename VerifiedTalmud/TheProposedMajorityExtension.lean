import VerifiedTalmud.Catalog
/-! 26a:11. Fix a crowded place and compare the two readings of Rabbi Shimon ben Elazar with a strict majority either way. This models the proposed inference only. Broad extends the rule to both majorities. -/
namespace Talmud.TheProposedMajorityExtension
open Catalog

def words : List String := ["שמע", "מינה", "הלכה", "כר\"ש", "בן", "אלעזר", "אפי'", "ברוב", "ישראל"]

abbrev finder (broad jewishMajority : Bool) := !jewishMajority || broad

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 3).take 3 = ["כר\"ש", "בן", "אלעזר"]) else
  false

theorem textualCase (broad : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 0).take 6 = ["שמע", "מינה", "הלכה", "כר\"ש", "בן", "אלעזר"]) ∧
    (finder broad false = true) := by
  refine ⟨by decide, ?_⟩
  cases broad <;> decide

theorem consequence (broad : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 6).take 3 = ["אפי'", "ברוב", "ישראל"]) ∧
    (finder broad true = true ↔ broad = true) := by
  refine ⟨by decide, ?_⟩
  cases broad <;> decide

end Talmud.TheProposedMajorityExtension
