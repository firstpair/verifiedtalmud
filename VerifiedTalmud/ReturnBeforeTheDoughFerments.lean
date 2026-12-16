import VerifiedTalmud.Catalog
/-! 5:2:4–5. The same six words describe how no one reached the figs first in either account. Start the clock after kneading. Express the narrative’s strict deadline as an equivalent bound after subtracting both journeys. -/
namespace Talmud.ReturnBeforeTheDoughFerments
open Catalog

def paragraph4 : List String := ["טַרְטִירוֹי", "דְּמַהֲלוּל", "הֲוָה", "סְלִיק", "שָׁבִית", "לְגַו", "בֵּית", "מִקְדְּשָׁא", "וְלָא", "הֲוָה", "בַּר", "נַשׁ", "קָרַץ", "לִתְאֵינַיָיא", "קֳדָמוֹיי", "מִינֵּיהּ."]
def paragraph5 : List String := ["בְּנוֹת", "צִפֹּרִי", "הֲווֹ", "סַלְקוּן", "שַׁבְתּוּן", "בְּגַו", "בֵּית", "מִקְדְּשָׁא", "וְלָא", "הֲוָה", "בַּר", "נַשׁ", "קָרַץ", "לִתְאֵינַיָיא", "קֳדָמוֹי", "מִינְהֹן.", "בְּנוֹת", "לוֹד", "הָיוּ", "לָשׁוֹת", "עִיסָּתָן", "וְעוֹלוֹת", "וּמִתְפַּלְלוֹת", "וְיוֹרְדוֹת", "עַד", "שֶׁלֹּא", "יַחְמִיצוּ."]

def words : List String := paragraph4 ++ paragraph5
abbrev fig150 (p : List String) := (p.drop 8).take 6
abbrev back150 (up prayer down : Nat) := up + prayer + down

theorem textualCase  :
    ((words.drop 0).take 2 = ["טַרְטִירוֹי", "דְּמַהֲלוּל"] ∧
     (words.drop 16).take 2 = ["בְּנוֹת", "צִפֹּרִי"] ∧
     (words.drop 24).take 6 = ["וְלָא", "הֲוָה", "בַּר", "נַשׁ", "קָרַץ", "לִתְאֵינַיָיא"]) ∧
    (fig150 paragraph4 = fig150 paragraph5 ∧ (fig150 paragraph4).length = 6) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (u p d limit : Nat) :
    ((words.drop 32).take 11 = ["בְּנוֹת", "לוֹד", "הָיוּ", "לָשׁוֹת", "עִיסָּתָן", "וְעוֹלוֹת", "וּמִתְפַּלְלוֹת", "וְיוֹרְדוֹת", "עַד", "שֶׁלֹּא", "יַחְמִיצוּ."]) ∧
    (back150 u p d < limit ↔ p < limit - (u+d)) := by
  refine ⟨by decide, ?_⟩
  unfold back150; omega

end Talmud.ReturnBeforeTheDoughFerments
