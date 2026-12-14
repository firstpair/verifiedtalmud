import VerifiedTalmud.Catalog
/-! 8:7:3. The flags mark a group made only of women, slaves and minors and the frivolity the baraita fears. Such a group is not formed; Bar Kappara gives the reason that they would bring the sancta to contempt. The flags mark a group made only of proselytes and their lack of care about the rules. Rabbi Yaakov bar Aḥa, citing Rabbi Issi, says no such group is formed, since they would bring the offering to disqualification. Rabbi Issi is not linked: the catalog has no entry that settles which Issi this is. -/
namespace Talmud.GroupsThatBringSanctaToContempt
open Catalog

def words : List String := ["תַּנֵּי.", "אֵין", "עוֹשִׂין", "חֲבוּרָה", "נָשִׁים", "וַעֲבָדִים", "וּקְטַנִּים", "מִפְּנֵי", "שֶׁהֵן", "מַרְבִּין", "בְּתִיפְלָה.", "תַּנֵּי", "בַּר", "קַפָּרָא.", "שֶׁלֹּא", "יָבִיאוּ", "אֶת", "הַקֳּדָשִׁים", "לִידֵי", "בִיזָיוֹן.", "רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא", "בְשֵׁם", "רִבִּי", "אִיסִּי.", "אֵין", "עוֹשִׂין", "חֲבוּרָה", "שֶׁלְגֵּרִים.", "מִתּוֹךְ", "שֶׁהֵן", "[מְקוּלְקָלִין", "אֵין]", "מְדַקְדְּקִין", "בּוֹ.", "וְהֵם", "מֵבִיאִין", "אוֹתוֹ", "לִידֵי", "פְסוּל."]

abbrev mayFormGroup (onlyWomenSlavesMinors frivolity : Bool) := !(onlyWomenSlavesMinors && frivolity)
abbrev proselyteGroup (onlyProselytes careless : Bool) := !(onlyProselytes && careless)

def inPassage (p : Person) : Bool :=
  if p = «bar-kappara» then decide ((words.drop 12).take 2 = ["בַּר", "קַפָּרָא."]) else
  if p = «rabbi-yaakov-b-acha» then decide ((words.drop 20).take 4 = ["רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «bar-kappara» = true ∧
     inPassage «rabbi-yaakov-b-acha» = true ∧
     (words.drop 1).take 6 = ["אֵין", "עוֹשִׂין", "חֲבוּרָה", "נָשִׁים", "וַעֲבָדִים", "וּקְטַנִּים"]) ∧
    (mayFormGroup true true = false ∧ mayFormGroup false f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (c : Bool) :
    (inPassage «bar-kappara» = true ∧
     inPassage «rabbi-yaakov-b-acha» = true ∧
     (words.drop 37).take 4 = ["וְהֵם", "מֵבִיאִין", "אוֹתוֹ", "לִידֵי"]) ∧
    (proselyteGroup true true = false ∧ proselyteGroup false c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.GroupsThatBringSanctaToContempt
