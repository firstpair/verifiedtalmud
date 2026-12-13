import VerifiedTalmud.Catalog
/-! 2:1:6. Using half-units avoids rounding in Rabbi Yirmeya’s examples. When losses have equal total value, the higher award is exactly the one with greater direct damage. Exchanging the direct and indirect roles leaves the amount unchanged exactly when the losses on the two boards are equal. -/
namespace Talmud.DirectAndSecondaryDamage
open Catalog

def words : List String := ["פִּיסְקָא.", "דָּרְסָה", "עַל", "הַכֵּלִי", "וּשְׁבָרַתּוּ", "רִבִּי", "יִרְמְיָה", "בָּעֵי.", "דָּרְסָה", "עַל", "נוֹד", "מָלֵא", "שֶׁמֶן.", "עַל", "הַנּוֹד", "מְשַׁלֵּם", "נֶזֶק", "שָׁלֵם", "וְעַל", "הַשֶּׁמֶן", "מְשַׁלֵּם", "חֲצִי", "נֶזֶק.", "הָיְתָה", "טַבֶּלָּה", "מוּנַחַת", "וּזְכוּכִית", "עָלֶיהָ.", "דָּרְסָה", "עַל", "גַּבֵּי", "הַטַּבֶּלָּה", "וְנִשְׁתַּבְּרוּ", "הַזְּכוּכִית.", "עַל", "הַטַּבֶּלָּה", "מְשַׁלֵּם", "נֶזֶק", "שָׁלֵם", "וְעַל", "הַזְּכוּכִית", "מְשַׁלֵּם", "חֲצִי", "נֶזֶק.", "הָיוּ", "שְׁתֵּי", "טַבֶּלִּיּוֹת", "זוֹ", "עַל", "גַּבֵּי", "זוֹ.", "דָּרְסָה", "עַל", "הָעֶלְיוֹנָה", "וְנִשְׁתַּבְּרָה", "הַשְּׁנִיָיה.", "עַל", "הָעֶלְיוֹנָה", "מְשַׁלֵּם", "נֶזֶק", "שָׁלֵם", "וְעַל", "הַתַּחְתּוֹנָה", "חֲצִי", "נֶזֶק", "הָיְתָה", "טַבֶּלָּה", "מוּנַחַת", "בִּרְשׁוּת", "הָרַבִּים", "דָּרְסָה", "עָלֶיהָ", "וְהִתִּיזָה", "וְהָלְכָה", "וְנִשְׁתַּבְּרָה", "בִרְשׁוּת", "הַיָּחִיד.", "אַחַר", "מִי", "אַתְּ", "מְהַלֵּךְ", "אַחַר", "דְּרִיסָתָהּ", "אוֹ", "אַחַר", "שְׁבִירָתָהּ", "אִין", "תֵּימַר.", "אַדְּרִיסָתָהּ", "פָּטוּר.", "אַשְּׁבִירָתָהּ", "חַיָיב."]

def doubled (direct indirect : Nat) := 2 * direct + indirect

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 5).take 2 = ["רִבִּי", "יִרְמְיָה"]) else
  false

theorem textualCase (a b c d : Nat) :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 13).take 10 = ["עַל", "הַנּוֹד", "מְשַׁלֵּם", "נֶזֶק", "שָׁלֵם", "וְעַל", "הַשֶּׁמֶן", "מְשַׁלֵּם", "חֲצִי", "נֶזֶק."] ∧
     (words.drop 34).take 10 = ["עַל", "הַטַּבֶּלָּה", "מְשַׁלֵּם", "נֶזֶק", "שָׁלֵם", "וְעַל", "הַזְּכוּכִית", "מְשַׁלֵּם", "חֲצִי", "נֶזֶק."]) ∧
    (a+b = c+d → (doubled a b > doubled c d ↔ a > c)) := by
  refine ⟨by decide, ?_⟩
  unfold doubled
  omega

theorem consequence (a b : Nat) :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 56).take 9 = ["עַל", "הָעֶלְיוֹנָה", "מְשַׁלֵּם", "נֶזֶק", "שָׁלֵם", "וְעַל", "הַתַּחְתּוֹנָה", "חֲצִי", "נֶזֶק"]) ∧
    (doubled a b = doubled b a ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  unfold doubled
  omega

end Talmud.DirectAndSecondaryDamage
