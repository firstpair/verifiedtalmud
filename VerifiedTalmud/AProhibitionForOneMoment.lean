import VerifiedTalmud.Catalog
/-! 13:6:2. Rabbi Eliezer’s historical test differs from a present-only test precisely when the impediment existed earlier and no longer exists. Under the historical rule, changes to present status cease to affect the answer exactly once a prior bar is established. The teaching distinguishes the first marriage and divorce from the return. -/
namespace Talmud.AProhibitionForOneMoment
open Catalog

def words : List String := ["הלכה:", "וּמוֹדִין", "חֲכָמִים", "כול׳.", "מַאי", "טַעֲמָא", "דְּרִבִּי", "לִעֶזֶר.", "מִפְּנֵי", "שֶׁעָמְדָה", "עָלָיו", "בְּאִיסּוּר", "שָׁעָה", "אַחַת.", "מוֹדִין", "חֲכָמִים", "לְרִבִּי", "לִעֶזֶר", "בִּקְטַנָּה", "שֶׁהִשִּׂיאָהּ", "אָבִיהָ", "וְנִתְגָּרָשָׁה", "שֶׁהִיא", "כִיתוֹמָה", "בְּחַיֵי", "אָבִיהָ.", "קִידּוּשֶׁיהָ", "וְגֵירוּשֶׁיהָ", "תוֹרָה.", "חֲזָרָתָהּ", "אֵינָהּ", "תּוֹרָה."]

def priorBar (past now : Bool) := past || now

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 16).take 2 = ["לְרִבִּי", "לִעֶזֶר"]) else
  false

theorem textualCase (p n : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 8).take 6 = ["מִפְּנֵי", "שֶׁעָמְדָה", "עָלָיו", "בְּאִיסּוּר", "שָׁעָה", "אַחַת."]) ∧
    (priorBar p n ≠ n ↔ p = true ∧ n = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases n <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 26).take 6 = ["קִידּוּשֶׁיהָ", "וְגֵירוּשֶׁיהָ", "תוֹרָה.", "חֲזָרָתָהּ", "אֵינָהּ", "תּוֹרָה."]) ∧
    (priorBar p true = priorBar p false ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.AProhibitionForOneMoment
