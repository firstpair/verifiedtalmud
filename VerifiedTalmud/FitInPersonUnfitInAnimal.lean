import VerifiedTalmud.Catalog
/-! 45b:11. The flag says whether it is an animal. A mother and her young, a tereifa, a caesarean birth. -/
namespace Talmud.FitInPersonUnfitInAnimal
open Catalog

def words : List String := ["מתני׳", "אלו", "כשרין", "באדם", "ופסולין", "בבהמה", "אותו", "ואת", "בנו", "טריפה", "ויוצא", "דופן", "ושנעבדה", "בהן", "עבירה", "ושהמית", "את", "האדם"]

abbrev fitPriest3594 (animal : Bool) : Bool := !animal

theorem textualCase  :
    ((words.drop 1).take 5 = ["אלו", "כשרין", "באדם", "ופסולין", "בבהמה"]) ∧
    (fitPriest3594 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 6 = ["אותו", "ואת", "בנו", "טריפה", "ויוצא", "דופן"]) ∧
    (fitPriest3594 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FitInPersonUnfitInAnimal
