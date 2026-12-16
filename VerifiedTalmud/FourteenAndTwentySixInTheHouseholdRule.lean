import VerifiedTalmud.Catalog
/-! 3:5:2. Number from day one. Restrict the fourteen followed by twenty-six to the household clause. The passage gives a different rule for pure foods. Use the two orders in the explicit conclusion, with true marking the female birth. Do not infer from this pair alone how to classify an uncertain case. -/
namespace Talmud.FourteenAndTwentySixInTheHouseholdRule
open Catalog

def words : List String := ["הלכה:", "הַמַּפֶּלֶת", "טוּמְטוּם", "וְאַנְדְרוֹגִינוֹס", "כול׳.", "כָּל", "הֵן", "דְּתַנִּינָן", "תֵּשֵׁב", "לַזָּכָר", "וְלַנְּקֵיבָה.", "י\"ד", "טְמֵאִין", "וכ\"ו", "טְהוֹרִין.", "נוֹתְנִין", "עָלֶיהָ", "חוֹמְרֵי", "זָכָר", "וְחוֹמְרֵי", "נְקֵיבָה.", "הָדָא", "דְאַתְּ", "אָמַר.", "לְבֵיתָהּ.", "אֲבָל", "לְטַהֳרוֹת", "תֵּשֵׁב", "לַנְּקֵיבָה.", "טוּמְטוּם", "וְזָכָר", "אַנְדְּרוֹגִינֹס", "וְזָכָר", "תֵּשֵׁב", "לַזָּכָר", "וְלַנְּקֵיבָה.", "וְחוֹשְׁשִׁין", "לְזָכָר.", "טוּמְטוּם", "וּנְקֵיבָה", "אַנְדְּרוֹגִינֹס", "וּנְקֵיבָה", "תֵּשֵׁב", "לַנְּקֵיבָה", "בִּלְבַד.", "וְאֵין", "חוֹשְׁשִׁין", "לְזָכָר.", "הָדָא", "אָמְרָה.", "יָלְדָה", "זָכָר", "וּנְקֵיבָה", "אוֹ", "נְקֵיבָה", "וְזָכָר", "תֵּשֵׁב", "לִנְקֵיבָה."]

abbrev second1140 (day : Nat) := 14 < day ∧ day ≤ 14+26
abbrev femaleOnly1140 (firstFemale secondFemale : Bool) := firstFemale || secondFemale

theorem textualCase (d : Nat) :
    ((words.drop 11).take 4 = ["י\"ד", "טְמֵאִין", "וכ\"ו", "טְהוֹרִין."] ∧
     (words.drop 21).take 8 = ["הָדָא", "דְאַתְּ", "אָמַר.", "לְבֵיתָהּ.", "אֲבָל", "לְטַהֳרוֹת", "תֵּשֵׁב", "לַנְּקֵיבָה."]) ∧
    (second1140 d ↔ 15 ≤ d ∧ d ≤ 40) := by
  refine ⟨by decide, ?_⟩
  unfold second1140
  omega

theorem consequence (f : Bool) :
    ((words.drop 48).take 10 = ["הָדָא", "אָמְרָה.", "יָלְדָה", "זָכָר", "וּנְקֵיבָה", "אוֹ", "נְקֵיבָה", "וְזָכָר", "תֵּשֵׁב", "לִנְקֵיבָה."]) ∧
    (femaleOnly1140 f (!f) = true ∧ femaleOnly1140 f (!f) = femaleOnly1140 (!f) f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.FourteenAndTwentySixInTheHouseholdRule
