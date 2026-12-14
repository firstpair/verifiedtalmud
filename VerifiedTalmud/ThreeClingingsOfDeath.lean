import VerifiedTalmud.Catalog
/-! 2:6:12. The first flag marks that the first man was the light of the world, the second that Eve caused his death. Both hold, so the light was handed to her. One each: niddah, ḥallah and lighting the light, three in all, and all three were handed to the woman. Rebbi Yose of the baraita is the Tanna. -/
namespace Talmud.ThreeClingingsOfDeath
open Catalog

def words : List String := ["וּבְהַדְלָקַת", "הַנֵּר.", "אָדָם", "הָרִאשׁוֹן", "נֵרוֹ", "שֶׁלְּעוֹלָם", "הָיָה.", "שֶׁנֶּאֱמַר", "נֵר", "אֱלֹהִים", "נִשְׁמַת", "אָדָם.", "וְגָרְמָה", "לוֹ", "חַוָּה", "מִיתָה.", "לְפִיכָךְ", "מָסְרוּ", "מִצְוַת", "הַנֵּר", "לָאִשָּׁה.", "תַּנֵּי.", "רִבִּי", "יוֹסֵי", "אוֹמֵר.", "שְׁלֹשָׁה", "דִיבְקֵי", "מִיתָה", "הֵן", "וֹשְׁלָשְׁתָּן", "נִמְסְרוּ", "לָאִשָּׁה.", "וְאֵילּוּ", "הֵן.", "מִצְוַת", "נִידָּה", "וּמִצְוַת", "חַלָּה", "וּמִצְוַת", "הַדְלָקָה."]

abbrev handedToWoman (lightOfWorld eveCausedDeath : Bool) := lightOfWorld && eveCausedDeath
abbrev clingings (niddah hallah lighting : Nat) : Nat := niddah + hallah + lighting

def inPassage (p : Person) : Bool :=
  if p = «adam» then decide ((words.drop 2).take 3 = ["אָדָם", "הָרִאשׁוֹן", "נֵרוֹ"]) else
  if p = «eve» then decide ((words.drop 12).take 3 = ["וְגָרְמָה", "לוֹ", "חַוָּה"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 22).take 3 = ["רִבִּי", "יוֹסֵי", "אוֹמֵר."]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «adam» = true ∧
     inPassage «eve» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 2).take 5 = ["אָדָם", "הָרִאשׁוֹן", "נֵרוֹ", "שֶׁלְּעוֹלָם", "הָיָה."]) ∧
    (handedToWoman true true = true ∧ handedToWoman l false = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence  :
    (inPassage «adam» = true ∧
     inPassage «eve» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 25).take 7 = ["שְׁלֹשָׁה", "דִיבְקֵי", "מִיתָה", "הֵן", "וֹשְׁלָשְׁתָּן", "נִמְסְרוּ", "לָאִשָּׁה."]) ∧
    (clingings 1 1 1 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeClingingsOfDeath
