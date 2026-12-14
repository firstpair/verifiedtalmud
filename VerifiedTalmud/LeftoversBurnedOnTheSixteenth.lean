import VerifiedTalmud.Catalog
/-! 7:10:1. Burning them overrides neither Shabbat nor a festival day. The flags record whether the day is Shabbat and whether it is a festival. The variable is the day of the month on which they would be burned, the sixteenth. -/
namespace Talmud.LeftoversBurnedOnTheSixteenth
open Catalog

def words : List String := ["משנה:", "הָעֲצָמוֹת", "וְהַגִּידִין", "וְהַנּוֹתָר", "יִשָּרְפוּ", "בְשִׁשָּׁה", "עָשָׂר.", "וְאִם", "חָל", "שִׁשָּׁה", "עָשָׂר", "לִהְיוֹת", "בַּשַּׁבָּת", "יִשָּרְפוּ", "בְּשִׁבְעָה", "עָשָׂר", "שֶׁאֵינָן", "דּוֹחִין", "לֹא", "אֶת", "הַשַּׁבָּת", "וְלֹא", "אֶת", "יוֹם", "טוֹב:"]

abbrev mayBurnToday (isShabbat isFestival : Bool) := !isShabbat && !isFestival
abbrev burnDay (sixteenthIsShabbat : Bool) (d : Nat) : Nat := cond sixteenthIsShabbat (d + 1) d

theorem textualCase (s f : Bool) :
    ((words.drop 16).take 9 = ["שֶׁאֵינָן", "דּוֹחִין", "לֹא", "אֶת", "הַשַּׁבָּת", "וְלֹא", "אֶת", "יוֹם", "טוֹב:"]) ∧
    (mayBurnToday s f = true ↔ s = false ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases f <;> decide

theorem consequence (d : Nat) :
    ((words.drop 7).take 9 = ["וְאִם", "חָל", "שִׁשָּׁה", "עָשָׂר", "לִהְיוֹת", "בַּשַּׁבָּת", "יִשָּרְפוּ", "בְּשִׁבְעָה", "עָשָׂר"]) ∧
    (d = 16 → burnDay true d = 17 ∧ burnDay false d = 16) := by
  refine ⟨by decide, ?_⟩
  intro h
  subst h
  exact ⟨rfl, rfl⟩

end Talmud.LeftoversBurnedOnTheSixteenth
