import VerifiedTalmud.Catalog
/-! 6:1:2. The count of thirteen is taken from the opening words. A true flag marks an opening narrower than the base. The teaching explains the shape as a safeguard against cheats. -/
namespace Talmud.ThirteenHornChests
open Catalog

def words : List String := ["הלכה:", "שְׁלֹשָׁה", "עָשָׂר", "שׁוֹפָרוֹת", "כול׳.", "תַּנֵּי.", "הַשּׁוֹפָרוֹת", "הַלָּלוּ", "עֲקוּמוֹת", "הָיוּ.", "צָרוֹת", "מִלְּמַעֲלָן", "וּרְחָבוֹת", "מִלְמַטָּן", "מִפְּנֵי", "הָרַמָּאִין."]

abbrev guarded (narrowTop : Bool) := narrowTop

theorem textualCase (n : Nat) :
    ((words.drop 1).take 3 = ["שְׁלֹשָׁה", "עָשָׂר", "שׁוֹפָרוֹת"]) ∧
    (n = 13 → n - 6 = 7) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (s : Bool) :
    ((words.drop 10).take 6 = ["צָרוֹת", "מִלְּמַעֲלָן", "וּרְחָבוֹת", "מִלְמַטָּן", "מִפְּנֵי", "הָרַמָּאִין."]) ∧
    (guarded s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ThirteenHornChests
