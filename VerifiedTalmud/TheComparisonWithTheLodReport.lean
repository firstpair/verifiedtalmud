import VerifiedTalmud.Catalog
/-! 16:6:3. Track only the passage’s two disqualifiers. The Lod report spells the name Ben Satra. The provisional link follows the parallel Ben Stada account in Sanhedrin 67a:14. The test records whether the description survives the stated objections. Passing it supplies no positive proof of scholarship. -/
namespace Talmud.TheComparisonWithTheLodReport
open Catalog

def words : List String := ["תַּמָּן", "תַּנִּינָן.", "הַמֵּסִית", "זֶה", "הַהֶדְיוֹט", "וְהַנִּיסֵּית", "זֶה", "הֶדְיוֹט.", "הָא", "חָכָם", "לֹא.", "מִכֵּיוָן", "שֶׁהוּא", "נִיסֵּית", "אֶין", "זֶה", "חָכָם.", "מִכֵּיוָן", "שֶׁהוּא", "מֵסִית", "אֶין", "זֶה", "חָכָם.", "מִכֵּיוָן", "שֶׁהוּא", "נִיסֵּית", "אֶין", "זֶה", "חָכָם.", "כֵּיצַד", "עוֹשִׂין", "לוֹ", "לְהַעֲרִים", "עָלָיו.", "מַכְמִינִים", "עָלָיו", "שְׁנֵי", "עֵדִים", "בְנֵי", "אָדָם", "בַּבַיִת", "הַפְּנִימִית", "וּמוֹשִׁיבִין", "אֹתוֹ", "בַּבַּיִת", "הַחִיצוֹן", "וּמַדְלִיקִין", "נֵר", "עַל", "גַּבָיו", "כְּדֵי", "שֶׁיְּהוּ", "רוֹאִין", "אוֹתוֹ", "וְשׁוֹמְעִין", "אֶת", "קוֹלוֹ.", "שֶׁכֵּן", "עָשׂוּ", "לְבֶן", "סַטְרָא", "בְּלוֹד", "שֶׁהִכְמִינוּ", "לוֹ", "שְׁנֵי", "תַלְמִידֵי", "חֲכָמִים", "וְהֶבִיאוּהוּ", "לְבֵית", "דִּין", "וּסְקָלוּהוּ.", "וְכֹה", "תֹמַר", "אָכֵן.", "שַׁנְיָיה", "הִיא", "דָמַר", "אֲנִי.", "אַף", "הָכָא", "אֲנִי.", "שֶׁלֹּא", "יִבְרַח", "וְיֵלֵךְ", "לוֹ", "וְיֵלֵךְ", "וְיַסִּית", "אֶת", "אֲחֵרִים", "עִמּוֹ."]

abbrev sage1858 (leads follows : Bool) := !(leads || follows)

def inPassage (p : Person) : Bool :=
  if p = «ben-stada» then decide ((words.drop 59).take 2 = ["לְבֶן", "סַטְרָא"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «ben-stada» = true ∧
     (words.drop 11).take 6 = ["מִכֵּיוָן", "שֶׁהוּא", "נִיסֵּית", "אֶין", "זֶה", "חָכָם."] ∧
     (words.drop 17).take 6 = ["מִכֵּיוָן", "שֶׁהוּא", "מֵסִית", "אֶין", "זֶה", "חָכָם."]) ∧
    (sage1858 a b ≠ (!a) ↔ a = false ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «ben-stada» = true ∧
     (words.drop 2).take 6 = ["הַמֵּסִית", "זֶה", "הַהֶדְיוֹט", "וְהַנִּיסֵּית", "זֶה", "הֶדְיוֹט."] ∧
     (words.drop 17).take 6 = ["מִכֵּיוָן", "שֶׁהוּא", "מֵסִית", "אֶין", "זֶה", "חָכָם."]) ∧
    (sage1858 a b = sage1858 b a ∧ (a ≠ b → sage1858 a b = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TheComparisonWithTheLodReport
