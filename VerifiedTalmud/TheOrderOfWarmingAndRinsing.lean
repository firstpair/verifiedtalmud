import VerifiedTalmud.Catalog
/-! 40b:3. The first field permits warming before rinsing. Rinsing first leaves water on the body that would be warmed. The second field contrasts the warmed cloth with the hot water vessel. The baraita extends the latter prohibition even to weekdays. -/
namespace Talmud.TheOrderOfWarmingAndRinsing
open Catalog

def words : List String := ["ת\"ר", "מתחמם", "אדם", "כנגד", "המדורה", "ויוצא", "ומשתטף", "בצונן", "ובלבד", "שלא", "ישתטף", "בצונן", "ויתחמם", "כנגד", "המדורה", "מפני", "שמפשיר", "מים", "שעליו", "ת\"ר", "מיחם", "אדם", "אלונטית", "ומניחה", "על", "בני", "מעים", "בשבת", "ובלבד", "שלא", "יביא", "קומקומוס", "של", "מים", "חמין", "ויניחנו", "על", "בני", "מעים", "בשבת", "ודבר", "זה", "אפי'", "בחול", "אסור", "מפני", "הסכנה"]

abbrev practices471 (wet kettle : Bool) := (!wet,!kettle)

theorem textualCase (w k : Bool) :
    ((words.drop 1).take 7 = ["מתחמם", "אדם", "כנגד", "המדורה", "ויוצא", "ומשתטף", "בצונן"] ∧
     (words.drop 15).take 4 = ["מפני", "שמפשיר", "מים", "שעליו"]) ∧
    ((practices471 w k).1 = true ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases k <;> decide

theorem consequence (w k : Bool) :
    ((words.drop 20).take 8 = ["מיחם", "אדם", "אלונטית", "ומניחה", "על", "בני", "מעים", "בשבת"] ∧
     (words.drop 40).take 7 = ["ודבר", "זה", "אפי'", "בחול", "אסור", "מפני", "הסכנה"]) ∧
    ((practices471 w k).2 = true ↔ k = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases k <;> decide

end Talmud.TheOrderOfWarmingAndRinsing
