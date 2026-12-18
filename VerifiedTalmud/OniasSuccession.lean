import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 6:3:7. SOURCE competing narratives after Simeon the Just. Compare the roles of Onias in the two accounts. His brother is called Simeon in the Jerusalem text. The proof makes no historical choice. -/
namespace Talmud.OniasSuccession
open Catalog

def narrative (teacher prior candidate : Person) (appointed jealous : Prop) :=
  prior = «shimon-hatzaddik» ∧ candidate = «חוניו» ∧ ((teacher = «rabbi-meir» ∧ appointed ∧ ¬ jealous) ∨
    (teacher = «rabbi-yehudah-b-ilai» ∧ ¬ appointed ∧ jealous))

def attribution7 : List String := ["אַרְבָּעִים", "שָׁנָה", "שִׁימֵּשׁ", "שִׁמְעוֹן", "הַצַּדִּיק", "אֶת", "יִשְׂרָאֵל", "בִּכְהוּנָּה", "גְדוֹלָה.", "וּבַשָּׁנָה", "הָאַחֲרוֹנָה", "אָמַר", "לָהֶן.", "בַּשָּׁנָה", "זוֹ", "אֲנִי", "מֵת.", "אָמְרוּ", "לוֹ.", "לְמִי", "נִמְנֶה", "אַחֲרֶיךָ.", "אָמַר", "לָהֶן.", "הֲרֵי", "נְחוֹנְיוֹן", "בְּנִי", "לִפְנֵיכֶם.", "הָלְכוּ", "וּמִינּוּ", "אֶת", "נְחוֹנְיוֹן.", "וְקִינֶּא", "בוֹ", "[שִׁמְעוֹן]", "אָחִיו", "וְהָלַךְ", "וְהִלְבִּישׁוֹ", "[אוּנְקְ]לָה", "וְחֲגָרוֹ", "(צוּצָל)", "[צִלְצָל].", "אָמַר", "לַהֶן.", "רְאוּ", "מַה", "נָדַר", "לַאֲהוּבָתוֹ.", "אָמַר", "לָהּ.", "לִכְשֶׁאַשַּׁמֵּשׁ", "בִּכְהוּנָּה", "גְדוֹלָה", "אֶלְבַּשׁ", "נַקְלָה", "שֶׁלָּיִךְ", "וְאַחְגּוֹר", "(בְּצוּצָל)", "[בְּצִלְצָל]", "שֶׁלָּיִךְ.", "בָּדְקוּ", "אֶת", "הַדְּבָרִים", "וְלֹא", "מָצְאוּ", "[אוֹתוֹ].", "אָמְרוּ.", "מִשָּׁם", "בָּרַח", "לְהַר", "הַמֶּלֶךְ.", "מִשָּׁם", "בָּרַח", "לְאַלֵכְסַנְדְּרִיאָה", "וְעָמַד", "וּבָנָה", "שָׁם", "מִזְבֵּחַ.", "וְקַרַא", "עָלָיו", "אֶת", "הַפָּסוּק", "הַזֶּה", "בַּיּוֹם", "הַהוּא", "יִהְיֶה", "מִזְבֵּחַ", "לַיי", "בְּתוֹךְ", "אֶרֶץ", "מִצְרָיִם.", "וַהֲרֵי", "הַדְּבָרִים", "קַל", "וָחוֹמֶר.", "וּמַה", "אִם", "זֶה", "שֶׁבָּרַח", "מִן", "הַשְּׂרָרָה", "רְאוּ", "הֵיאַךְ", "נְחַזֵּר", "עָלֶיהָ", "בַסּוֹף.", "מִי", "שֶׁהוּא", "נִכְנַס", "וְיוֹצֵא", "עַל", "אַחַת", "כַּמָּה", "וְכַמָּה.", "תַּנֵּי.", "זוֹ", "דִבְרֵי", "רִבִּי", "מֵאִיר.", "רִבִּי", "יְהוּדָה", "אוֹמֵר.", "לֹא", "כִי", "אֶלָּא", "מִינּוּ", "אֶת", "שִׁמְעוֹן.", "וְקִינֶּא", "בוֹ", "נְחוֹנְייוֹן", "אָחִיו", "וְהָלַךְ", "וְהִלְבִּישׁוֹ", "נַקְלָה", "וְחֲגָרוֹ", "(צוּצָל)", "[צִלְצָל].", "אָמַר", "לַהֶן.", "רְאוּ", "מַה", "נָדַר", "לַאֲהוּבָתוֹ", "כול׳", "הֵיךְ", "קַדְמִיָיא.", "וַהֲרֵי", "הַדְּבָרִים", "קַל", "וָחוֹמֶר.", "וּמַה", "אִם", "מִי", "שֶׁלֹּא", "נִכְנַס", "לַשְּׂרָרָה", "רְאוּ", "הֵיאַךְ", "הֶעֱשִׂיא", "אֶת", "יִשְׂרָאֵל", "לַעֲבוֹדָה", "זָרָה.", "מִי", "שֶׁהוּא", "נִכְנַס", "וְיוֹצֵא", "עַל", "אַחַת", "כַּמָּה", "וְכַמָּה."]

def participant (p : Person) : Bool :=
  if p = «simeon-brother-of-onias» then decide ((attribution7.drop 125).take 3 = ["מִינּוּ", "אֶת", "שִׁמְעוֹן."]) else
  false

theorem roles (t : Person) (a j : Prop) (h : narrative t «shimon-hatzaddik» «חוניו» a j) :
    (participant «simeon-brother-of-onias» = true) ∧
    ((a ↔ ¬ j) ∧ (a ↔ t = «rabbi-meir») ∧ (j ↔ t = «rabbi-yehudah-b-ilai»)) := by
  refine ⟨by decide, ?_⟩
  have n : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold narrative at h
  grind

theorem alternatives (a j : Prop) :
    (participant «simeon-brother-of-onias» = true) ∧
    (narrative «rabbi-meir» «shimon-hatzaddik» «חוניו» a j ↔ narrative «rabbi-yehudah-b-ilai» «shimon-hatzaddik» «חוניו» j a) := by
  refine ⟨by decide, ?_⟩
  have n : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  simp [narrative,n,Ne.symm n,and_comm]

theorem distinguish (a j k : Prop) :
    (participant «simeon-brother-of-onias» = true) ∧
    (¬ (narrative «rabbi-meir» «shimon-hatzaddik» «חוניו» a j ∧ narrative «rabbi-yehudah-b-ilai» «shimon-hatzaddik» «חוניו» a k)) := by
  refine ⟨by decide, ?_⟩
  have n : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  simp [narrative,n,Ne.symm n]
  grind

end Talmud.OniasSuccession
