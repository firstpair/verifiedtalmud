import VerifiedTalmud.Catalog
/-! 1:3:3. For inadvertent sowing, the sanction depends on ordinary recoverability. Both classes then have the same treatment as an ordinarily unrecoverable seed. -/
namespace Talmud.RecoveryOfForgottenTevel
open Catalog

def words : List String := ["תַּנִּי", "אֵין", "זוֹרְעִין", "טֵבֵל", "וְלֹא", "מְחַפִּין", "טֵבֵל", "אֲבָל", "מְחַפִּין", "עִם", "הַגּוֹי", "טֵבֵל.", "הַשֹּׁכֵחַ", "וְזָרַע", "טֵבֵל", "פָּטוּר", "שֶׁכְּבָר", "אָבַד.", "בַּדָּבָר", "שֶׁאֵין", "דַּרְכּוֹ", "לְהִתְלַקֵּט", "אֲבָל", "בַּדָּבָר", "שֶׁדַּרְכּוֹ", "לְהִתְלַקֵּט", "קוֹנְסִין", "אוֹתוֹ", "שֶׁיְּלַקֵּט", "אוֹתוֹ", "בְּלֹא", "צֶמַח.", "אֲבָל", "אִם", "צוֹמֵחַ", "נַעֲשֶׂה", "כַדָּבָר", "שֶׁאֵין", "דַּרְכּוֹ", "לְהִתְלַקֵּט."]

abbrev recover367 (collectible sprouted : Bool) := collectible && !sprouted

theorem textualCase (c : Bool) :
    ((words.drop 23).take 9 = ["בַּדָּבָר", "שֶׁדַּרְכּוֹ", "לְהִתְלַקֵּט", "קוֹנְסִין", "אוֹתוֹ", "שֶׁיְּלַקֵּט", "אוֹתוֹ", "בְּלֹא", "צֶמַח."]) ∧
    (recover367 c false = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    ((words.drop 32).take 8 = ["אֲבָל", "אִם", "צוֹמֵחַ", "נַעֲשֶׂה", "כַדָּבָר", "שֶׁאֵין", "דַּרְכּוֹ", "לְהִתְלַקֵּט."]) ∧
    (recover367 c true = recover367 false false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.RecoveryOfForgottenTevel
