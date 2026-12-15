import VerifiedTalmud.Catalog
/-! 40a:2–3. The first flag marks a woman, the second a flow that has left the body. A woman is impure once the blood reaches the outer chamber; a zav or one with an emission only when it leaves. The first flag marks that he sensed the quaking of his limbs, the second that he holds back the emission. Having sensed it, he eats in purity only if he holds it back. -/
namespace Talmud.OuterChamberAndTheQuakingPriest
open Catalog

def paragraph2 : List String := ["כל", "הנשים", "מטמאות", "בבית", "החיצון", "שנאמר", "(ויקרא", "טו,", "יט)", "דם", "יהיה", "זובה", "בבשרה", "אבל", "הזב", "ובעל", "קרי", "אינן", "מטמאין", "עד", "שתצא", "טומאתן", "לחוץ"]
def paragraph3 : List String := ["היה", "אוכל", "בתרומה", "והרגיש", "שנזדעזעו", "אבריו", "אוחז", "באמה", "ובולע", "את", "התרומה", "ומטמאין", "בכל", "שהוא", "אפילו", "כעין", "החרדל", "ובפחות", "מכן"]

def words : List String := paragraph2 ++ paragraph3
abbrev impureWithin (woman reachedOutside : Bool) : Bool := woman || reachedOutside
abbrev eatsPure (sensed holds : Bool) : Bool := !sensed || holds

theorem textualCase (r : Bool) :
    ((words.drop 0).take 5 = ["כל", "הנשים", "מטמאות", "בבית", "החיצון"]) ∧
    (impureWithin true r = true ∧ impureWithin false r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (h : Bool) :
    ((words.drop 29).take 5 = ["אוחז", "באמה", "ובולע", "את", "התרומה"]) ∧
    (eatsPure true h = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.OuterChamberAndTheQuakingPriest
