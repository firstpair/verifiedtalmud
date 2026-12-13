import VerifiedTalmud.Catalog
/-! 2:9:6. For Rav Ḥiyya bar Yosef’s arrangement to leave at least two companions if one steps aside, three is the minimum. Adding the husband to the two scholars produces the same group size, while the scholars alone could not absorb one absence. -/
namespace Talmud.ThreeStudentsOnTheRoad
open Catalog

def words : List String := ["רִבִּי", "חִיָיה", "בַּר", "יוֹסֵף", "שָׁלַח", "בָּתָר", "אִיתְּתֵיהּ.", "אָמַר.", "יִסְקוּן", "עִימָּהּ", "תְּלָתָא", "תַּלְמִידִין.", "שֶׁאִם", "יַפְנֶה", "אֶחָד", "מֵהֶן", "לְצוֹרְכוֹ", "תִּתְיָיחֵד", "עִם", "שְׁנַיִם.", "וְהָא", "תַנִּינָן.", "מוֹסְרִין", "לוֹ", "שְׁנֵי", "תַלְמִידֵי", "חֲכָמִים", "שֶׁמָּא", "יָבוֹא", "עָלֶיהָ", "בַדֶּרֶךְ.", "אָמַר", "רִבִּי", "אָבִין.", "וּבַעֲלָהּ.", "הֲרֵי", "שְׁלֹשָׁה.", "אַף", "הוּא", "שָׂכַר", "לָהּ", "אֶת", "הַבַּיִת", "וְהוּא", "מַעֲלֶה", "לָהּ", "מְזוֹנוֹת", "וְלֹא", "הָיָה", "מִתְיָיחֵד", "עִמָּהּ", "אֶלָּא", "בִּפְנֵי", "בָנֶיהָ.", "וְקָרָא", "עַל", "עַצְמוֹ", "הַפָּסוּק", "הַזֶּה", "יָגַעְתִּי", "בְאַנְחָתִי", "וּמְנוּחָה", "לֹא", "מָצָאתִי."]

def sufficient (escorts : Nat) := 2 ≤ escorts - 1

def inPassage (p : Person) : Bool :=
  if p = «rav-hiyya-b-yosef» then decide ((words.drop 0).take 4 = ["רִבִּי", "חִיָיה", "בַּר", "יוֹסֵף"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rav-hiyya-b-yosef» = true ∧
     (words.drop 8).take 4 = ["יִסְקוּן", "עִימָּהּ", "תְּלָתָא", "תַּלְמִידִין."] ∧
     (words.drop 12).take 8 = ["שֶׁאִם", "יַפְנֶה", "אֶחָד", "מֵהֶן", "לְצוֹרְכוֹ", "תִּתְיָיחֵד", "עִם", "שְׁנַיִם."]) ∧
    (sufficient n ↔ 3 ≤ n) := by
  refine ⟨by decide, ?_⟩
  unfold sufficient
  omega

theorem consequence (scholars : Nat) :
    (inPassage «rav-hiyya-b-yosef» = true ∧
     (words.drop 22).take 5 = ["מוֹסְרִין", "לוֹ", "שְׁנֵי", "תַלְמִידֵי", "חֲכָמִים"] ∧
     (words.drop 34).take 3 = ["וּבַעֲלָהּ.", "הֲרֵי", "שְׁלֹשָׁה."]) ∧
    (scholars = 2 → ¬ sufficient scholars ∧ sufficient (scholars+1)) := by
  refine ⟨by decide, ?_⟩
  unfold sufficient
  omega

end Talmud.ThreeStudentsOnTheRoad
