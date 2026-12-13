import VerifiedTalmud.Catalog
/-! 1:5:5. Under Rabbi Huna’s distinction exactly the counts from three through nine meet the older-tree count alone. Starting from three productive saplings, the numerical requirement for saplings still needs at least seven more. -/
namespace Talmud.HunaTreeThresholds
open Catalog

def words : List String := ["תַּנֵּי", "נְטִיעָה", "מֵעֵין", "עֶשֶׂר", "וּזְקֵינָה", "מֵעֵין", "שָׁלֹשׁ.", "אִתָא", "חֲמֵי", "נְטִיעָה", "שֶׁהִיא", "נִרְאֵית", "כִּזְקֵינָה", "אַתְּ", "נוֹתֵן", "לָהּ", "כִּזְקֵינָה", "וְאַתְּ", "אָמַר", "נְטִיעָה", "מֵעֵין", "עֶשֶׂר.", "אָמַר", "רִבִּי", "חוּנָה", "מַהוּ", "מֵעֵין", "עֶשֶׂר", "שֶׁאֵין", "נְטִיעָה", "מֵעֵין", "שָׁלֹשׁ.", "שֶׁלֹּא", "תֹאמַר", "שָׁלֹשׁ", "נְטִיעוֹת", "שֶׁהֵן", "עוֹשׂוֹת", "כְּעֶשֶׂר", "שֶׁאֵינָן", "עוֹשׂוֹת.", "וְדִכְוָותָהּ", "שָׁלֹשׁ", "זְקֵינוֹת", "שֶׁהֵן", "עוֹשׂוֹת", "כְּעֶשֶׂר", "שֶׁאֵינָן", "עוֹשׂוֹת", "לְפוּם", "כֵּן", "צָרִיךְ", "מֵימַר", "נְטִיעָה", "מֵעֵין", "עֶשֶׂר."]

def countMet (young : Bool) (count : Nat) := if young then 10 ≤ count else 3 ≤ count

def inPassage (p : Person) : Bool :=
  if p = «rebbi-huna» then decide ((words.drop 23).take 2 = ["רִבִּי", "חוּנָה"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rebbi-huna» = true ∧
     (words.drop 0).take 7 = ["תַּנֵּי", "נְטִיעָה", "מֵעֵין", "עֶשֶׂר", "וּזְקֵינָה", "מֵעֵין", "שָׁלֹשׁ."] ∧
     (words.drop 22).take 10 = ["אָמַר", "רִבִּי", "חוּנָה", "מַהוּ", "מֵעֵין", "עֶשֶׂר", "שֶׁאֵין", "נְטִיעָה", "מֵעֵין", "שָׁלֹשׁ."]) ∧
    ((countMet false n ∧ ¬ countMet true n) ↔ 3 ≤ n ∧ n ≤ 9) := by
  refine ⟨by decide, ?_⟩
  simp only [countMet, ite_true, Bool.false_eq_true, ite_false]
  omega

theorem consequence (n : Nat) :
    (inPassage «rebbi-huna» = true ∧
     (words.drop 32).take 9 = ["שֶׁלֹּא", "תֹאמַר", "שָׁלֹשׁ", "נְטִיעוֹת", "שֶׁהֵן", "עוֹשׂוֹת", "כְּעֶשֶׂר", "שֶׁאֵינָן", "עוֹשׂוֹת."]) ∧
    (countMet true (3+n) ↔ 7 ≤ n) := by
  refine ⟨by decide, ?_⟩
  change 10 ≤ 3+n ↔ _
  omega

end Talmud.HunaTreeThresholds
