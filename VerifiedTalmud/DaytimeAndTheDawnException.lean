import VerifiedTalmud.Catalog
/-! 2:5:4–5. Within the morning, compare sunrise with the after-dawn validity rule stated in the opening mishnah. Times denote the first permissible instants at each threshold. Apply the same morning thresholds to the second act on its designated day, assuming dawn precedes sunrise. -/
namespace Talmud.DaytimeAndTheDawnException
open Catalog

def paragraph4 : List String := ["אֵין", "קוֹרִין", "אֶת", "הַמְּגִילָּה", "עַד", "שֶׁתָּנֵץ", "הַחַמָּה.", "דְּכְתִיב", "בַּיּוֹם", "אֲשֶׁר", "סִיבְּרוּ", "אוֹיְבֵי", "הַיְּהוּדִים", "לִשְׁלוֹט", "בָּהֶם."]
def paragraph5 : List String := ["וְלֹא", "מוֹלִים.", "דִּכְתִיב", "וּבַיּוֹם", "הַשְּׁמִינִי", "יִמּוֹל", "בְּשַׂר", "עָרְלָתוֹ."]

def words : List String := paragraph4 ++ paragraph5
abbrev ordinary395 (rise time : Nat) := rise ≤ time
abbrev valid395 (dawn time : Nat) := dawn ≤ time

theorem textualCase (d r t : Nat) :
    ((words.drop 0).take 7 = ["אֵין", "קוֹרִין", "אֶת", "הַמְּגִילָּה", "עַד", "שֶׁתָּנֵץ", "הַחַמָּה."]) ∧
    (valid395 d t ∧ ¬ ordinary395 r t ↔ d ≤ t ∧ t < r) := by
  refine ⟨by decide, ?_⟩
  unfold ordinary395 valid395
  omega

theorem consequence (d r t : Nat) :
    ((words.drop 15).take 8 = ["וְלֹא", "מוֹלִים.", "דִּכְתִיב", "וּבַיּוֹם", "הַשְּׁמִינִי", "יִמּוֹל", "בְּשַׂר", "עָרְלָתוֹ."]) ∧
    (d < r → ordinary395 r t → valid395 d t) := by
  refine ⟨by decide, ?_⟩
  unfold ordinary395 valid395
  omega

end Talmud.DaytimeAndTheDawnException
