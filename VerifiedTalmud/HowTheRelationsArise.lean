import VerifiedTalmud.Catalog
/-! 1:1:23. Married to his paternal half-brother; three cases are explained. Two brothers married two sisters. -/
namespace Talmud.HowTheRelationsArise
open Catalog

def words : List String := ["אֲחוֹתוֹ", "מֵאִמּוֹ.", "נְשׂוּאָה", "לְאָחִיו", "מֵאָבִיו.", "אֲחוֹת", "אִמּוֹ.", "גְּבַר", "וּבְרֵיהּ", "נָסְבִין", "תַּרְתֵּין", "אַחֲוָון.", "אֲחוֹת", "אִשְׁתּוֹ.", "תְּרֵין", "אַחִין", "נְסִיבִין", "לְתַרְתֵּין", "אַחֲוָון."]

abbrev cases2602 : List String := ["maternal halfsister","mother’s sister","wife’s sister"]

theorem textualCase  :
    ((words.drop 0).take 5 = ["אֲחוֹתוֹ", "מֵאִמּוֹ.", "נְשׂוּאָה", "לְאָחִיו", "מֵאָבִיו."]) ∧
    (cases2602.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 7 = ["אֲחוֹת", "אִשְׁתּוֹ.", "תְּרֵין", "אַחִין", "נְסִיבִין", "לְתַרְתֵּין", "אַחֲוָון."]) ∧
    (cases2602.getLast? = some "wife’s sister") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HowTheRelationsArise
