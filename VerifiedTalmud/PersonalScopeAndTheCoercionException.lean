import VerifiedTalmud.Catalog
/-! 10:6:2. The passage limits this ground to the person concerned. Another woman’s act does not supply it. Holding the other premises fixed, coercion removes this ground. The test concerns only the stated exclusion. -/
namespace Talmud.PersonalScopeAndTheCoercionException
open Catalog

def words : List String := ["הלכה:", "מִי", "שֶׁהָלְכָה", "אִשְׁתּוֹ", "לִמְדִינַת", "הַיָּם", "כול׳.", "כְּתִיב", "וְשָׁכַב", "אִישׁ", "אוֹתָהּ.", "שְׁכִיבָתָהּ", "אוֹסְרָתָהּ", "וְאֵין", "שְׁכִיבַת", "אַחֶרֶת", "אוֹסְרָתָהּ.", "וְאָמַר", "אַף", "הָכָא", "תַּחַת", "אִישֵׁךְ.", "פְּרָט", "לְאוֹנְסִין."]

abbrev applies446 (hers voluntary : Bool) := hers && voluntary

theorem textualCase (v : Bool) :
    ((words.drop 11).take 6 = ["שְׁכִיבָתָהּ", "אוֹסְרָתָהּ", "וְאֵין", "שְׁכִיבַת", "אַחֶרֶת", "אוֹסְרָתָהּ."]) ∧
    (applies446 false v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (h : Bool) :
    ((words.drop 20).take 4 = ["תַּחַת", "אִישֵׁךְ.", "פְּרָט", "לְאוֹנְסִין."]) ∧
    (applies446 h true ≠ applies446 h false ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.PersonalScopeAndTheCoercionException
