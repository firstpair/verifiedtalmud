import VerifiedTalmud.Catalog
/-! 2:6:3. The first flag marks one worthy like Joshua, whom God would tell to rise, the second that he prays on behalf of the community. The younger Rabbi Yannai, who has no catalog entry, is left unnamed. The flags are as before. It applies only to an individual praying for the community. -/
namespace Talmud.WhoMayFallOnHisFace
open Catalog

def words : List String := ["רִבִּי", "יַנַּאי", "זְעִירָא", "בְשֶׁם", "אַבְהָתֵיהּ.", "כָּל", "מִי", "שֶׁאֵינוֹ", "כָשֵׁר", "כִּיהוֹשֻׁעַ", "שֶׁאִם", "יִפּוֹל", "עַל", "פָּנָיו", "וְיֹאמַר", "לוֹ", "הַקָּדוֹשׁ", "בָּרוּךְ", "הוּא", "קוּם", "לָךְ.", "אַל", "יִפּוֹל.", "[וּ]בִלְבַד", "יָחִיד", "עַל", "הַצִּיבּוּר."]

abbrev mayFall (likeJoshua forCommunity : Bool) : Bool := likeJoshua || !forCommunity

theorem textualCase (c : Bool) :
    ((words.drop 5).take 5 = ["כָּל", "מִי", "שֶׁאֵינוֹ", "כָשֵׁר", "כִּיהוֹשֻׁעַ"]) ∧
    (mayFall true c = true ∧ mayFall false true = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (j : Bool) :
    ((words.drop 23).take 4 = ["[וּ]בִלְבַד", "יָחִיד", "עַל", "הַצִּיבּוּר."]) ∧
    (mayFall j false = true) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

end Talmud.WhoMayFallOnHisFace
