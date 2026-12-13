import VerifiedTalmud.Catalog
/-! 9:1:5. From day one to day eight, counting both dates gives eight days but only seven day boundaries. The result holds under any uniform shift of the dates. Against the objection answered by Rabbi Idi, a single inclusive day from the first leaves seven further dated days through the eighth. -/
namespace Talmud.ChaldeanImagesDelay
open Catalog

def words : List String := ["כְּתִיב", "וַיָּחֵלּוּ", "בְּאֶחָד", "לַחוֹדֶשׁ", "הָרִאשׁוֹן", "לְקַדֵּשׁ", "וּבְיוֹם", "שְׁמוֹנָה", "לַחוֹדֶשׁ.", "וַהֲלֹא", "בְיוֹם", "אֶחָד", "הָיוּ", "יְכוֹלִין", "לְבָעֵר", "כָּל", "עֲבוֹדָה", "זָרָה", "שֶׁהָיָה", "שָׁם.", "אָמַר", "רִבִּי", "אִידִי.", "מִפְּנֵי", "צַלְמֵי", "כַשְׂדִּים", "שֶׁהָיוּ", "חֲקוּקִים", "בַּשָּׁשַׁר.", "כְּתִיב", "כָּל", "לְבָבוֹ", "הֵכִין", "לִדְרוֹשׁ", "הָאֱלֹהִים", "יְי", "אֱלֹהֵי", "אֲבוֹתָיו", "רִבִּי", "סִימוֹן", "בַּר", "זַבְדִּי", "וְרִבִּי", "שְׁמוּאֵל", "בַּר", "נַחְמָנִי.", "חַד", "אָמַר.", "אֲפִילוּ", "עָשָׂה", "כַמָּה", "בְטָהֳרַת", "הַקֹּדֶשׁ", "לֹא", "יָצָא", "יְדֵי", "טָהֳרַת", "הַקֹּדֶשׁ.", "וְחוֹרָנָה", "אָמַר.", "אֲפִילוּ", "כָּל", "מַעֲשִׂים", "טוֹבִים", "שֶׁעָשָׂה", "לֹא", "יָצָא", "יְדֵי", "טָהֳרַת", "הַקּוֹדֶשׁ."]

def elapsed (finish start : Nat) := finish - start

theorem textualCase (offset : Nat) :
    ((words.drop 1).take 8 = ["וַיָּחֵלּוּ", "בְּאֶחָד", "לַחוֹדֶשׁ", "הָרִאשׁוֹן", "לְקַדֵּשׁ", "וּבְיוֹם", "שְׁמוֹנָה", "לַחוֹדֶשׁ."]) ∧
    (elapsed (offset + 8) (offset + 1) = 7 ∧ elapsed (offset + 8) (offset + 1) + 1 = 8) := by
  refine ⟨by decide, ?_⟩
  unfold elapsed
  omega

theorem consequence (start finish : Nat) :
    ((words.drop 9).take 20 = ["וַהֲלֹא", "בְיוֹם", "אֶחָד", "הָיוּ", "יְכוֹלִין", "לְבָעֵר", "כָּל", "עֲבוֹדָה", "זָרָה", "שֶׁהָיָה", "שָׁם.", "אָמַר", "רִבִּי", "אִידִי.", "מִפְּנֵי", "צַלְמֵי", "כַשְׂדִּים", "שֶׁהָיוּ", "חֲקוּקִים", "בַּשָּׁשַׁר."]) ∧
    (start = 1 → finish = 8 → elapsed finish start + 1 = 1 + 7) := by
  refine ⟨by decide, ?_⟩
  unfold elapsed
  omega

end Talmud.ChaldeanImagesDelay
