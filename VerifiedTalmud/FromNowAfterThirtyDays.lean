import VerifiedTalmud.Catalog
/-! 7:3:6. A true flag selects Rabbi’s view of the wording “from now, after thirty days.” The paragraph applies it to a deed of manumission. The paragraph repeats the dispute for a declaration of ownerlessness. Two cases agree exactly when judged by the same view. -/
namespace Talmud.FromNowAfterThirtyDays
open Catalog

def words : List String := ["אַף", "בְגֵט", "שִׁיחְרוּר", "כֵּן.", "הֲרֵי", "גֵּט", "שִׁחְרוּרָךְ", "מֵעַכְשָׁיו", "לְאַחַר", "ל", "יוֹם.", "עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "הֲרֵי", "זֶה", "גֵּט.", "עַל", "דַּעְתִּין", "דְּרַבָנִין", "אֵינוֹ", "גֵּט.", "אַף", "בְּהֶבְקֵר", "כֵּן.", "שָׂדִי", "מוּבְקֶרֶת", "מֵעַכְשָׁיו", "לְאַחַר", "ל", "יוֹם.", "עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "מוּבְקֶרֶת.", "עַל", "דַּעְתִּין", "דְּרַבָנִין", "אֵינָהּ", "מוּבְקֶרֶת.", "אַף", "בְּהֶקְדֵּשׁ", "כֵּן.", "כָּל", "עַמָּא", "מוֹדֵיי.", "אֲמִירָתִי", "לַגְּבוֹהַּ", "כִּמְסִירָתִי", "לְהֶדְיוֹט.", "אַף", "בְּקִידּוּשִׁין", "כֵּן.", "אַשְׁכָּח", "תַּנֵּי.", "רִבִּי", "אוֹמֵר.", "מְקוּדֶּשֶׁת", "קִידּוּשִׁין", "גְּמוּרִין."]

abbrev valid (rabbiView : Bool) := rabbiView

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 55).take 2 = ["רִבִּי", "אוֹמֵר."]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 11).take 6 = ["עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "הֲרֵי", "זֶה", "גֵּט."] ∧
     (words.drop 17).take 5 = ["עַל", "דַּעְתִּין", "דְּרַבָנִין", "אֵינוֹ", "גֵּט."]) ∧
    (valid r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 22).take 3 = ["אַף", "בְּהֶבְקֵר", "כֵּן."] ∧
     (words.drop 31).take 4 = ["עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "מוּבְקֶרֶת."]) ∧
    (valid a = valid b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.FromNowAfterThirtyDays
