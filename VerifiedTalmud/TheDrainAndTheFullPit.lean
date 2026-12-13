import VerifiedTalmud.Catalog
/-! 8:9:2. Rabbi Mana pairs a requirement to plug the opening with a prohibition on pouring. The two positions generate opposed rulings on pouring exactly when they differ on plugging. If we know only the two answers, they fit the reported pairing if and only if exactly one of “must plug” and “may pour” holds. -/
namespace Talmud.TheDrainAndTheFullPit
open Catalog

def words : List String := ["הלכה:", "פיס׳.", "שִׁיעֲרוּ", "מְקוֹם", "תַּשְׁמִישׁ", "לָאָדָם", "סְאָתַיִם.", "וְאַרְבַּע", "אַמּוֹת", "מַבְלִיעוֹת", "סְאָתַיִם.", "נִיקְבָּה", "הָעוּקָה.", "אִית", "תַּנֵּי.", "אֵין", "צָרִיךְ", "לַפּוּק.", "וְאִית", "תַּנֵּי.", "צָרִיךְ", "לַפּוּק.", "נִתְמַלְּאֵת", "הָעוּקָה.", "אִית", "תַּנֵּי.", "צָרִיךְ", "לִשְׁפּוֹךְ.", "אִית", "תַּנֵּי.", "אֵין", "צָרִיךְ.", "אָמַר", "רִבִּי", "מָנָא.", "חַד", "תַּנָּא", "הוּא.", "מָאן", "דָּמַר.", "צָרִיךְ", "לַפּוּק.", "אוֹסֵר", "לִשְׁפּוֹךְ.", "מָאן", "דָּמַר.", "אֵין", "צָרִיךְ", "לַפּוּק.", "מוּתָּר", "לִשְׁפּוֹךְ.", "אָמַר", "לֵיהּ", "רִבִּי", "חִיָיה", "בַּר", "מַרְיָיה.", "הָכִי", "אָמַר", "רִבִּי", "יוֹנְה", "אָבוּךְ", "הָוָה", "בר.", "קַטיפְרָס.", "מִבִּפנִים", "אֲפִילוּ", "יוֹתֵר", "מֵעֶשֶׂר", "מוּתָּר.", "מִבַּחוּץ", "אֲפִילוּ", "פָּחוּת", "מֵעֶשֶׂר", "מוּתָּר.", "אֶלָּא", "אֲנָן", "קַיָימִין", "בְּשָׁוֶוה."]

def mayPour (requiresPlug : Bool) := !requiresPlug

def inPassage (p : Person) : Bool :=
  if p = «rabbi-mana-(ii)» then decide ((words.drop 33).take 2 = ["רִבִּי", "מָנָא."]) else
  false

theorem textualCase (p q : Bool) :
    (inPassage «rabbi-mana-(ii)» = true ∧
     (words.drop 35).take 3 = ["חַד", "תַּנָּא", "הוּא."] ∧
     (words.drop 38).take 6 = ["מָאן", "דָּמַר.", "צָרִיךְ", "לַפּוּק.", "אוֹסֵר", "לִשְׁפּוֹךְ."] ∧
     (words.drop 44).take 7 = ["מָאן", "דָּמַר.", "אֵין", "צָרִיךְ", "לַפּוּק.", "מוּתָּר", "לִשְׁפּוֹךְ."]) ∧
    (mayPour p ≠ mayPour q ↔ p ≠ q) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases q <;> decide

theorem consequence (p q : Bool) :
    (inPassage «rabbi-mana-(ii)» = true ∧
     (words.drop 38).take 6 = ["מָאן", "דָּמַר.", "צָרִיךְ", "לַפּוּק.", "אוֹסֵר", "לִשְׁפּוֹךְ."] ∧
     (words.drop 44).take 7 = ["מָאן", "דָּמַר.", "אֵין", "צָרִיךְ", "לַפּוּק.", "מוּתָּר", "לִשְׁפּוֹךְ."]) ∧
    (mayPour p = q ↔ (p || q) = true ∧ (p && q) = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases q <;> decide

end Talmud.TheDrainAndTheFullPit
