import VerifiedTalmud.Catalog
/-! 6:1:2–5. Use a numerical attribute of each animal. A pair can satisfy the minimum count while differing in that attribute. For each kind already paired the additional equality reading requires the two attribute values to agree. -/
namespace Talmud.PluralAndEqualityInThePairedOfferings
open Catalog

def paragraph2 : List String := ["הלכה:", "שְׁנֵי", "שְׂעִירֵי", "יוֹם", "הַכִּיפּוּרִים", "כול׳.", "שְׂעִירִים.", "מִיעוּט", "שְׂעִירִים", "שְׁנַיִם.", "אִם", "כֵּן", "לָמָּה", "נֶאֲמָר", "שְׁנֵי.", "שֶׁיְּהוּ", "שָׁוִין."]
def paragraph3 : List String := ["[כְּבָשִׂים.", "מִיעוּט", "כְּבָשִׂים", "שְׁנַיִם.", "אִם", "כֵּן", "לָמָּה", "נֶאֲמָר", "שְׁנֵי.", "שֶׁיְּהוּ", "שָׁוִין.]"]
def paragraph4 : List String := ["צִפֹּרִים.", "מִיעוּט", "צִפֹּרִים", "שְׁתַּיִם.", "אִם", "כֵּן", "לָמָּה", "נֶאֱמַר", "שְׁתֵּי.", "שֶׁיְּהוּ", "שָׁווֹת."]
def paragraph5 : List String := ["חֲצוֹצְרוּת.", "מִיעוּט", "חֲצוֹצְרוֹת", "שְׁתַּיִם.", "אִם", "כֵּן", "לָמָּה", "נֶאֱמַר", "שְׁתֵּי.", "שֶׁיְּהוּ", "שָׁווֹת."]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
abbrev pairOnly (a b : Nat) := [a,b].length = 2
abbrev matched (a b : Nat) := pairOnly a b ∧ a = b

theorem textualCase (n : Nat) :
    ((words.drop 7).take 3 = ["מִיעוּט", "שְׂעִירִים", "שְׁנַיִם."] ∧
     (words.drop 10).take 7 = ["אִם", "כֵּן", "לָמָּה", "נֶאֲמָר", "שְׁנֵי.", "שֶׁיְּהוּ", "שָׁוִין."]) ∧
    (pairOnly n (n+1) ∧ ¬ matched n (n+1)) := by
  refine ⟨by decide, ?_⟩
  simp [matched,pairOnly]

theorem consequence (a b : Nat) :
    ((words.drop 28).take 4 = ["צִפֹּרִים.", "מִיעוּט", "צִפֹּרִים", "שְׁתַּיִם."] ∧
     (words.drop 39).take 11 = ["חֲצוֹצְרוּת.", "מִיעוּט", "חֲצוֹצְרוֹת", "שְׁתַּיִם.", "אִם", "כֵּן", "לָמָּה", "נֶאֱמַר", "שְׁתֵּי.", "שֶׁיְּהוּ", "שָׁווֹת."]) ∧
    (matched a b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  simp [matched,pairOnly]

end Talmud.PluralAndEqualityInThePairedOfferings
