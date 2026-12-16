import VerifiedTalmud.Catalog
/-! 3:2:3. The exposition pairs the two names in order with two blessings. The first speaks in the first person and credits the addressee, identified by the preceding gloss as Jacob. The second beneficiary is the Egyptian household and the verse names Joseph explicitly. The two pairs therefore share neither the credited person nor the beneficiary. -/
namespace Talmud.TwoHouseholdsBlessedForAnother
open Catalog

def words : List String := ["כָּתוּב", "וְאַנְשֵׁי", "בָבֶל", "עָשׂוּ", "אֶת", "סֻכּוֹת", "בְּנוֹת.", "תַּרְנְגוֹלְתָא", "וּפְרַחֶיהָ.", "וְאַנְשֵׁי", "כוּת", "עָשׂוּ", "אֶת", "נֵרְגַל.", "רִיגְלֵיהּ", "דְּיַעֲקֹב", "וְרִיגְלֵיהּ", "דְּיוֹסֵף.", "נִיחַשְׁתִּי", "וַיְבָרֲכֵנִי", "יְי", "בִּגְלָלֶךָ.", "וַיְבָרֶךְ", "יְי", "אֶת", "בֵּית", "הַמִּצְרִי", "בִּגְלַל", "יוֹסֵף.", "וְאַנְשֵׁי", "חֲמָת", "עָשׂוּ", "אֶת", "אֲשִׁימָה.", "אִימְרָא", "כְּמַה", "דְתֵימַר", "וְהַכֹּהֵן", "יְכַפֵּר", "עָלָיו", "בְּאֵיל", "הָאָשָׁם.", "וְהָעַוִּים", "עָשׂוּ", "אֶת", "נִבְחַן.", "כַּלְבָּא.", "וְאֶת", "תַּרְתָּק.", "חֲמָרָא.", "וְהַסְפַרְוִים", "שׁוֹרְפִים", "אֶת", "בְּנֵיהֶם", "בָּאֵשׁ.", "טַוְוסָא", "וּפִיסְיוֹנֶי."]

abbrev blessing992 := [(«jacob», "speaker"), («joseph», "Egyptian household")]

def inPassage (p : Person) : Bool :=
  if p = «jacob» then decide ((words.drop 15).take 1 = ["דְּיַעֲקֹב"]) else
  if p = «joseph» then decide ((words.drop 16).take 2 = ["וְרִיגְלֵיהּ", "דְּיוֹסֵף."]) else
  false

theorem textualCase  :
    (inPassage «jacob» = true ∧
     inPassage «joseph» = true ∧
     (words.drop 14).take 4 = ["רִיגְלֵיהּ", "דְּיַעֲקֹב", "וְרִיגְלֵיהּ", "דְּיוֹסֵף."] ∧
     (words.drop 18).take 4 = ["נִיחַשְׁתִּי", "וַיְבָרֲכֵנִי", "יְי", "בִּגְלָלֶךָ."]) ∧
    ((«jacob», "speaker") ∈ blessing992 ∧ («joseph», "speaker") ∉ blessing992) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «jacob» = true ∧
     inPassage «joseph» = true ∧
     (words.drop 22).take 7 = ["וַיְבָרֶךְ", "יְי", "אֶת", "בֵּית", "הַמִּצְרִי", "בִּגְלַל", "יוֹסֵף."]) ∧
    ((«joseph», "Egyptian household") ∈ blessing992 ∧ («jacob», "Egyptian household") ∉ blessing992 ∧ «jacob» ≠ «joseph») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoHouseholdsBlessedForAnother
