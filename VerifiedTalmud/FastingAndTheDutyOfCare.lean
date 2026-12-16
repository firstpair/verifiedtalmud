import VerifiedTalmud.Catalog
/-! 11a:18. The question challenges Rabbi Elazar. The resolution on 11b limits the praise to someone able to tolerate the fast. The second field marks a fast beyond the person’s capacity. The Gemara separates the two circumstances. -/
namespace Talmud.FastingAndTheDutyOfCare
open Catalog

def words : List String := ["ומי", "אמר", "רבי", "אלעזר", "הכי", "והאמר", "ר'", "אלעזר", "לעולם", "ימוד", "אדם", "עצמו"]

abbrev fasting184 (fast tolerable : Bool) := (fast && tolerable, fast && !tolerable)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 2).take 2 = ["רבי", "אלעזר"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 0).take 5 = ["ומי", "אמר", "רבי", "אלעזר", "הכי"]) ∧
    ((fasting184 true t).1 = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (f t : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 5).take 7 = ["והאמר", "ר'", "אלעזר", "לעולם", "ימוד", "אדם", "עצמו"]) ∧
    (¬ ((fasting184 f t).1 = true ∧ (fasting184 f t).2 = true)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases t <;> decide

end Talmud.FastingAndTheDutyOfCare
