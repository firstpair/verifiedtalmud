import VerifiedTalmud.Catalog
/-! 2:2:2. Count completed days and possibly a further part of a day before the stated turning of the soil. The special credit can close a one-day shortfall. Treat the unspecified extra time as any positive whole number of days. The resulting difference is an interval starting at three. Leave the separately mentioned grazing case aside. -/
namespace Talmud.SproutingInMudAndDryGround
open Catalog

def words : List String := ["הלכה:", "עַד", "כַּמָּה", "הִיא", "מַזְרָעַת", "עַד", "כְּדֵי", "שֶׁתְּהֵא", "בָאָרֶץ", "שְׁלֹשָׁה", "יָמִים", "בִּמְקוֹם", "הַטִּינָּא", "אֲבָל", "לֹא", "בִּמְקוֹם", "הַגְּרִיד", "בְּעָיָא", "הִיא", "יָתֵר.", "וְתַנֵּי", "כֵּן", "מִקְצַת", "הַיּוֹם", "כְּכוּלּוֹ", "בִּמְקוֹם", "הַטִּינָּא", "וְאִם", "צִימְּחָה", "וְהוֹרִיד", "בְּהֶמְתּוֹ", "לְתוֹכָהּ", "וְקִירְטְמָתָהּ", "הֲרֵי", "זוּ", "מוּתֶּרֶת."]
def context2s2p1 : List String := ["משנה:", "הָיְתָה", "שָׂדֵהוּ", "זְרוּעָה", "חִטִּים", "וְנִמְלַךְ", "לְזוֹרְעָהּ", "שְׂעוֹרִים", "יַמְתִּין", "לָהּ", "עַד", "שֶׁיַּתְלִיעַ", "וְיוֹפֵךְ", "וְאַחַר", "כָּךְ", "יִזְרַע.", "אִם", "צָמְחָה", "לֹא", "יֹאמַר", "אֶזְרַע", "וְאַחַר", "כָּךְ", "אוֹפֵךְ.", "אֶלָּא", "הוֹפֵךְ", "וְאַחַר", "כָּךְ", "זוֹרֵעַ.", "כַּמָּה", "יְהִי", "חָרוּשׁ", "כְּתַלְמֵי", "הָרְבִיעָה.", "אַבָּא", "שָׁאוּל", "אוֹמֵר", "כְּדֵי", "שֶׁלֹּא", "יְשַׁיֵיר", "רוֹבַע", "לְבֵית", "סְאָה."]


def credited (days : Nat) (partDay : Bool) := days + (if partDay then 1 else 0)
def sufficient (mud : Bool) (days extra : Nat) :=
  (if mud then 3 else 3 + extra) ≤ days

theorem partialDay (d x : Nat) (p : Bool) :
    ((context2s2p1.drop 24).take 5 = ["אֶלָּא", "הוֹפֵךְ", "וְאַחַר", "כָּךְ", "זוֹרֵעַ."] ∧
     (words.drop 9).take 4 = ["שְׁלֹשָׁה", "יָמִים", "בִּמְקוֹם", "הַטִּינָּא"] ∧
     (words.drop 22).take 5 = ["מִקְצַת", "הַיּוֹם", "כְּכוּלּוֹ", "בִּמְקוֹם", "הַטִּינָּא"]) ∧
    (sufficient true (credited d p) x ∧ ¬ sufficient true d x ↔ d = 2 ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> simp [sufficient, credited] <;> omega

theorem dryGround (d x : Nat) :
    ((words.drop 13).take 7 = ["אֲבָל", "לֹא", "בִּמְקוֹם", "הַגְּרִיד", "בְּעָיָא", "הִיא", "יָתֵר."]) ∧
    (0 < x → (sufficient true d x ∧ ¬ sufficient false d x ↔ 3 ≤ d ∧ d < 3+x)) := by
  refine ⟨by decide, ?_⟩
  simp [sufficient] <;> omega

end Talmud.SproutingInMudAndDryGround
