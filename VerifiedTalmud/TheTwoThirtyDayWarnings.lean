import VerifiedTalmud.Catalog
/-! 8:1:7. Preserve the negative in the second clause, parenthesized in the English. This records the wording before the challenge. Wine, impurity and shaving are named in the extension beyond the term. That list alone does not settle the earlier question of punishment. -/
namespace Talmud.TheTwoThirtyDayWarnings
open Catalog

def words : List String := ["נָזַרְתִּי", "וְאֵינִי", "יוֹדֵעַ", "מַה", "נָזַרְתִּי", "אִם", "לְעַכְשָׁיו", "אִם", "לְאַחַר", "זְמָן.", "אָמְרוּ", "לוֹ.", "זוֹ", "לְעַכְשָׁיו", "וְזוֹ", "לְאַחַר", "זְמָן.", "שָׁתָה", "יַיִן", "בְּתוֹךְ", "ל̇", "יָמִים", "הָרִאשׁוֹנִים", "לוֹקֶה.", "בְּתוֹךְ", "ל̇", "הָאַחֲרוֹנִים", "אֵינוֹ", "לוֹקֶה.", "וְחָשׁ", "לוֹמַר", "שֶׁמָּא", "הָרִאשׁוֹנִים", "בְּתוֹךְ", "נְזִירוּתוֹ", "וְהָאַחֲרוֹנִים", "לְאַחַר", "נְזִירוּתוֹ.", "כָּל", "יְמֵי", "נִזְרוֹ.", "לַעֲשׂוֹת", "יָמִים", "שֶׁלְּאַחַר", "מְלֹאת", "כִּבְתוֹךְ", "מְלֹאת", "לְיַיִן", "לְטוּמְאָה", "וּלְתִגְלַחַת."]

abbrev outcome402 := (words[23]?, (words.drop 27).take 2)

theorem textualCase  :
    ((words.drop 17).take 12 = ["שָׁתָה", "יַיִן", "בְּתוֹךְ", "ל̇", "יָמִים", "הָרִאשׁוֹנִים", "לוֹקֶה.", "בְּתוֹךְ", "ל̇", "הָאַחֲרוֹנִים", "אֵינוֹ", "לוֹקֶה."]) ∧
    (outcome402 = (some "לוֹקֶה.", ["אֵינוֹ","לוֹקֶה."])) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 41).take 9 = ["לַעֲשׂוֹת", "יָמִים", "שֶׁלְּאַחַר", "מְלֹאת", "כִּבְתוֹךְ", "מְלֹאת", "לְיַיִן", "לְטוּמְאָה", "וּלְתִגְלַחַת."]) ∧
    (words.drop 47 = ["לְיַיִן","לְטוּמְאָה","וּלְתִגְלַחַת."]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheTwoThirtyDayWarnings
