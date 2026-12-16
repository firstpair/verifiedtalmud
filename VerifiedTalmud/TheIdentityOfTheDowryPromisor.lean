import VerifiedTalmud.Catalog
/-! 108b:15. The term for his son-in-law locates the undertaking with the father. The idiom for the subsequent default completes the fragment. In Admon’s argument on 109a the bride distinguishes her father’s default from breaking her own promise. This models her personal undertaking only. -/
namespace Talmud.TheIdentityOfTheDowryPromisor
open Catalog

def words : List String := ["מתני׳", "הפוסק", "מעות", "לחתנו", "ופשט", "לו", "את", "הרגל"]

abbrev personal174 (selfPromised failed : Bool) := selfPromised && failed

theorem textualCase  :
    ((words.drop 1).take 7 = ["הפוסק", "מעות", "לחתנו", "ופשט", "לו", "את", "הרגל"]) ∧
    (words[3]? = some "לחתנו" ∧ words.drop 4 = ["ופשט","לו","את","הרגל"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool) :
    ((words.drop 1).take 3 = ["הפוסק", "מעות", "לחתנו"]) ∧
    (personal174 true f ≠ personal174 false f ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.TheIdentityOfTheDowryPromisor
