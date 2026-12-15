import VerifiedTalmud.Catalog
/-! 12:2:3. “On condition that I support your daughter for five years, as long as you are with me”: if the wife dies or is divorced the support stops. The flags mark the first marriage and the wife still with him. Only for the first marriage: if he divorced and took her back, the stipulation does not revive. The parallel saying is Rebbi Ḥanina’s (רבי חנינה), left unnamed as the plain Jerusalem spelling is ambiguous. -/
namespace Talmud.FiveYearsWhileYouAreWithMe
open Catalog

def words : List String := ["מֵתָה", "אֵינָהּ", "עִמָּהּ.", "נִתְגָּרְשָׁה", "אֵין", "עִמָּהּ.", "הֶחֱזִירָהּ.", "מָאן", "דְּאָמַר.", "לִכְתוּבָּה", "אֲבָל", "לֹא", "לִתְנָאִין", "תַּנֵּי.", "מָאן", "דְּאָמַר.", "בֵּין", "לִכְתוּבָּה", "בֵין", "לִתְנָאִין.", "מַה", "הֲנֵי.", "הַפִּיקְחִים", "הָיוּ", "כוֹתְבִין.", "עַל", "מְנָת", "שֶׁאֲנִי", "זָן", "אֶת", "בִּתֵּךְ", "חָמֵשׁ", "שָׁנִים", "כָּל", "זְמַן", "שֶׁאַתְּ", "עִמִּי.", "וְתַנֵּי", "עֲלָהּ.", "וּבִלְבַד", "מִן", "הַנִּישּׂוּאִין", "הָרִאשׁוֹנִים.", "וְאַתיָיא", "כַּיי", "דָמַר", "רִבִּי", "חֲנִינָה.", "הַמֵּשִׂיא", "אֶת", "בְּנוֹ", "בַּבַּיִת", "זָכָה", "בַבַּיִת.", "וּבִלְבַד", "מִן", "הַנִּישּׂוּאִין", "הָרִאשׁוֹנִים."]

abbrev supportOwed (firstMarriage withHim : Bool) (years : Nat) : Nat := if firstMarriage && withHim then years else 0

theorem textualCase  :
    ((words.drop 25).take 8 = ["עַל", "מְנָת", "שֶׁאֲנִי", "זָן", "אֶת", "בִּתֵּךְ", "חָמֵשׁ", "שָׁנִים"]) ∧
    (supportOwed true true 5 = 5 ∧ supportOwed true false 5 = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 37).take 3 = ["וְתַנֵּי", "עֲלָהּ.", "וּבִלְבַד"]) ∧
    (supportOwed false true 5 = 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FiveYearsWhileYouAreWithMe
