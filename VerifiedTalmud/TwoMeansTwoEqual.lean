import VerifiedTalmud.Catalog
/-! 4:1:2–5. The minimum of a plural is two, so “two” must teach something more: that the two be equal. (The English renders שעירים as “rams”; the Hebrew word means goats.) The same reasoning is applied to goats, sheep, birds and trumpets: four cases in all. -/
namespace Talmud.TwoMeansTwoEqual
open Catalog

def paragraph2 : List String := ["הלכה:", "שְׁבוּעַת", "הָעֵדוּת", "כול׳.", "שְׂעִירִים.", "מִיעוּט", "שְׂעִירִים", "שְׁנַיִם.", "מַה", "תַלְמוּד", "לוֹמַר", "שְׁנֵי.", "שֶׁיְּהוּ", "שָׁוִין."]
def paragraph3 : List String := ["כְּבָשִׂים.", "מִיעוּט", "כְּבָשִׂים", "שְׁנַיִם.", "אִם", "כֵּן", "מַה", "תַלְמוּד", "לוֹמַר", "שְׁנֵי.", "שֶׁיְּהוּ", "שְׁנֵיהֶן", "שָׁוִין."]
def paragraph4 : List String := ["צִפֹּרִים.", "מִיעוּט", "צִפֹּרִים", "שְׁנַיִם.", "אִם", "כֵּן", "מַה", "תַלְמוּד", "לוֹמַר", "שְׁתֵּי.", "שֶׁיְּהוּ", "שְׁנֵיהֶן", "שָׁוִין."]
def paragraph5 : List String := ["חֲצוֹצְרוֹת.", "מִיעוּט", "חֲצוֹצְרוֹת", "שְׁתַּיִם.", "אִם", "כֵּן", "מַה", "תַלְמוּד", "לוֹמַר", "שְׁתֵּי.", "שֶׁיְּהוּ", "שְׁתֵּיהֵן", "שָׁווֹת."]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
abbrev pairsTaughtEqual : List String := ["goats","sheep","birds","trumpets"]
abbrev minimum (plural : Bool) : Nat := if plural then 2 else 1

theorem textualCase  :
    ((words.drop 5).take 9 = ["מִיעוּט", "שְׂעִירִים", "שְׁנַיִם.", "מַה", "תַלְמוּד", "לוֹמַר", "שְׁנֵי.", "שֶׁיְּהוּ", "שָׁוִין."]) ∧
    (minimum true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 41).take 12 = ["מִיעוּט", "חֲצוֹצְרוֹת", "שְׁתַּיִם.", "אִם", "כֵּן", "מַה", "תַלְמוּד", "לוֹמַר", "שְׁתֵּי.", "שֶׁיְּהוּ", "שְׁתֵּיהֵן", "שָׁווֹת."]) ∧
    (pairsTaughtEqual.length = 4 ∧ minimum false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoMeansTwoEqual
