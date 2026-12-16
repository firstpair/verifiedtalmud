import VerifiedTalmud.Catalog
/-! 55a:1. Apply the proposed universal principle to one class of objects without endorsing that principle. The rhetorical reading of Zephaniah observes that humans too are worshipped. Preserving humanity conflicts with universal removal on that ground. -/
namespace Talmud.TheHumanCounterexampleInZephaniah
open Catalog

def words : List String := ["(צפניה", "א,", "ב)", "אסוף", "אסף", "כל", "מעל", "פני", "האדמה", "נאם", "ה'", "אסף", "אדם", "ובהמה", "אסף", "עוף", "השמים", "ודגי", "הים", "והמכשלות", "את", "הרשעים", "[וגו']", "וכי", "מפני", "שהרשעים", "נכשלים", "בהן", "יאבדם", "מן", "העולם", "והלא", "לאדם", "הן", "עובדין", "(צפניה", "א,", "ג)", "והכרתי", "את", "האדם", "מעל", "פני", "האדמה", "[וגו']"]

abbrev universal473 (worshipped removed : Bool) := worshipped = true → removed = true

def inPassage (p : Person) : Bool :=
  if p = «zephaniah» then decide ((words.drop 0).take 1 = ["(צפניה"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «zephaniah» = true ∧
     (words.drop 23).take 8 = ["וכי", "מפני", "שהרשעים", "נכשלים", "בהן", "יאבדם", "מן", "העולם"]) ∧
    (universal473 true r ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «zephaniah» = true ∧
     (words.drop 31).take 4 = ["והלא", "לאדם", "הן", "עובדין"] ∧
     (words.drop 38).take 6 = ["והכרתי", "את", "האדם", "מעל", "פני", "האדמה"]) ∧
    (¬ universal473 true false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheHumanCounterexampleInZephaniah
