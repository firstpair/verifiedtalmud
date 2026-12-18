import VerifiedTalmud.Catalog
/-! 8:2:6. The flag says whether the place is a synagogue or study house. Degradation of sacred things. -/
namespace Talmud.NotBurningOilInSynagogues
open Catalog

def words : List String := ["וְלֹא", "שֶׁמֶן", "שְׂרֵיפָה", "לֹא", "בְבָתֵּי", "כְּנֵיסִיּוֹת", "וְלֹא", "בְבָתֵּי", "מִדְרָשׁוֹת", "מִפְּנֵי", "בִּיזָּיוֹן", "קֳדָשִׁים."]

abbrev allowed2655 (holyPlace : Bool) : Bool := !holyPlace

theorem textualCase  :
    ((words.drop 0).take 6 = ["וְלֹא", "שֶׁמֶן", "שְׂרֵיפָה", "לֹא", "בְבָתֵּי", "כְּנֵיסִיּוֹת"]) ∧
    (allowed2655 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 3 = ["מִפְּנֵי", "בִּיזָּיוֹן", "קֳדָשִׁים."]) ∧
    (allowed2655 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NotBurningOilInSynagogues
