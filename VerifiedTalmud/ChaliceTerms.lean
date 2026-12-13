import VerifiedTalmud.Catalog
/-! 9:7:2. The gloss, explanation and scriptural example of the vessel. -/
namespace Talmud.ChaliceTerms
open Catalog

def words : List String := ["הלכה:", "הַגּוֹנֵב", "אֶת", "הַקַּסְוָוה", "כול׳.", "קַסְוָוה.", "קִיסְטָא.", "רַב", "יְהוּדָה", "אָמַר.", "כֵּלִי", "מִשֶּׁל", "בֵּית", "הַמִּקְדָּשׁ", "הָיָה.", "כְּמַה", "דְתֵימַר", "וְאֵת", "קְשׂוֹת", "הַנָּסֶךְ."]

def context (p : Person) := if p = «rav-yehudah-b-yechezkel» then (words.drop 10).take 5 else []
theorem vessel : context «rav-yehudah-b-yechezkel» = ["כֵּלִי","מִשֶּׁל","בֵּית","הַמִּקְדָּשׁ","הָיָה."] ∧
    words.drop 18 = ["קְשׂוֹת","הַנָּסֶךְ."] := by decide
theorem gloss : words[6]? = some "קִיסְטָא." ∧ "קִיסְטָא." ∉ context «rav-yehudah-b-yechezkel» ∧
    words[5]? ≠ words[6]? := by decide

end Talmud.ChaliceTerms
