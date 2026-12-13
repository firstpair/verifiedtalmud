import VerifiedTalmud.Catalog
/-! Sanhedrin 109b:13–14. Index the four names interpreted in order, then test the proposed addition. -/
namespace Talmud.KorahSequence
open Catalog

def derash : List String := ["קרח", "שנעשה", "קרחה", "בישראל", "בן", "יצהר", "בן", "שהרתיח", "עליו", "את", "כל", "העולם", "כצהרים", "בן", "קהת", "בן", "שהקהה", "שיני", "מולידיו", "בן", "לוי", "בן", "שנעשה", "לויה", "בגיהנם"]

def sequence := [«korach»,«izhar»,«kehat»,«levi»]
theorem extractNames :
    [derash[0]?, derash[5]?, derash[14]?, derash[20]?] = ["קרח","יצהר","קהת","לוי"].map some ∧
    sequence.Nodup := by decide
theorem middle (p : Person) :
    p ∈ sequence ∧ p ≠ «korach» ∧ p ≠ «levi» ↔ p = «izhar» ∨ p = «kehat» := by
  have : «izhar» ≠ «korach» ∧ «izhar» ≠ «levi» ∧ «kehat» ≠ «korach» ∧ «kehat» ≠ «levi» := by decide
  simp only [sequence,List.mem_cons,List.not_mem_nil]
  grind
theorem proposal (p : Person) :
    p ∈ sequence ++ [«jacob»] ∧ p ∉ sequence ↔ p = «jacob» := by
  have : «jacob» ∉ sequence := by decide
  simp only [List.mem_append,List.mem_singleton]
  grind

end Talmud.KorahSequence
