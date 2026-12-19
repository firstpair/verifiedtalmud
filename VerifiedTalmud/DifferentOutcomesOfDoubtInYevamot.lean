import VerifiedTalmud.Catalog
/-! 7:4:4–5. Use the local explanation of the two uncertainties. On the stated assumptions one threshold disables eating teruma, the other enables it. No general rule about all doubts is inferred. For the collapse case let each possible order of death give a different answer about the bond. Possible obligation warrants release while levirate marriage needs certainty. The text groups this doubt with the co-wife cases. -/
namespace Talmud.DifferentOutcomesOfDoubtInYevamot
open Catalog

def paragraph4 : List String := ["סָפֵק", "שֶׁהוּא", "בֶן", "תֵּשַׁע", "שָׁנִים", "וְיוֹם", "אֶחָד", "סָפֵק", "שֶׁאֵינוֹ.", "כְּמִי", "שֶׁהוּא", "בֶן", "תֵּשַׁע", "שָׁנִים", "וְיוֹם", "אֶחָד", "לִפְסוֹל.", "סָפֵק", "שֶׁהֵבִיא", "שְׁתֵּי", "שְׂעָרוֹת", "סָפֵק", "שֶׁלֹּא", "הֵבִיא", "שְׁתֵּי", "שְׂעָרוֹת.", "כְּמִי", "שֶׁהֵבִיא", "שְׁתֵּי", "שְׂעָרוֹת", "לְהַאֲכִיל."]
def paragraph5 : List String := ["נָפַל", "הַבַּיִת", "עָלָיו", "וְעַל", "בַּת", "אָחִיו", "וְאֵין", "יָדוּעַ", "אֵי", "זוֹ", "מֵהֶן", "מֵת", "רִאשׁוֹן.", "צָרָתָהּ", "חוֹלֶצֶת", "וְלֹא", "מִתְיַיבֶּמֶת.", "וְהָכָא", "אֲתִינָן", "מִיתְנֵי", "סְפֵיקוֹת.", "אֶלָּא", "בְגִין", "דְּתַנִּינָן", "צָרוֹת", "תַנִּינָן", "סְפֵק", "צָרוֹת."]

def words : List String := paragraph4 ++ paragraph5
def permitsFood (disablingTest thresholdMet : Bool) := disablingTest != thresholdMet
def mayRequire (first second : Bool) := first || second
def certain (first second : Bool) := first && second

theorem textualCase (disable : Bool) :
    ((words.drop 9).take 8 = ["כְּמִי", "שֶׁהוּא", "בֶן", "תֵּשַׁע", "שָׁנִים", "וְיוֹם", "אֶחָד", "לִפְסוֹל."] ∧
     (words.drop 26).take 5 = ["כְּמִי", "שֶׁהֵבִיא", "שְׁתֵּי", "שְׂעָרוֹת", "לְהַאֲכִיל."]) ∧
    (permitsFood disable true ≠ permitsFood (!disable) true ∧ (permitsFood disable true = true ↔ disable = false)) := by
  refine ⟨by decide, ?_⟩
  cases disable <;> decide

theorem consequence (x y : Bool) :
    ((words.drop 37).take 7 = ["וְאֵין", "יָדוּעַ", "אֵי", "זוֹ", "מֵהֶן", "מֵת", "רִאשׁוֹן."] ∧
     (words.drop 44).take 4 = ["צָרָתָהּ", "חוֹלֶצֶת", "וְלֹא", "מִתְיַיבֶּמֶת."] ∧
     (words.drop 52).take 7 = ["אֶלָּא", "בְגִין", "דְּתַנִּינָן", "צָרוֹת", "תַנִּינָן", "סְפֵק", "צָרוֹת."]) ∧
    ((mayRequire x y = true ∧ certain x y = false) ↔ x ≠ y) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases y <;> decide

end Talmud.DifferentOutcomesOfDoubtInYevamot
