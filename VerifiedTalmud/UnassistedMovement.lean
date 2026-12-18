import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yoma 5:1:7. Rabbi Yannai disqualifies motion by a non-priest. Rabbi Abba distinguishes spontaneous motion in response to the spilled-liquid objection.
MODEL: Hold the disputed motion spontaneous. Compare the proposed restriction to inward rolling with Rabbi Abba’s reply in defense of Rabbi Yannai. Test whether each answer accounts for the Mishnah’s validity, not a ruling on the converse.
-/
namespace Talmud.UnassistedMovement
open Catalog

def test (v : Person) (reply : Person) (inward outward broadReply : Prop) := v=«rabbi-yannai» ∧ reply=«rabbi-abba» ∧ (inward ∨ outward) ∧ ¬(inward ∧ outward) ∧ (broadReply ∨ inward)

def attribution7 : List String := ["הִילּוּךְ", "בְּזָר", "מָהוּ.", "חִזְקִיָּה", "אָמַר.", "הִילּוּךְ", "בְּזָר", "כָּשֵׁר.", "רִבִּי", "יַנַּאי", "אָמַר.", "הִילּוּךְ", "בְּזָר", "פָּסוּל.", "מַתְנִיתַה", "פְלִיגָא", "עַל", "רִבִּי", "יַנַּאי.", "קִבֵּל", "בִּימִינוֹ", "וְנָתַן", "בִּשְׂמֹאלוֹ", "יַחֲזִיר", "לִימִינוֹ.", "וּשְׂמֹאלֹו", "לֹא", "כְזָר", "הִיא.", "תִּיפְתָּר", "שֶׁהָיְתָה", "שְׂמֹאלוֹ", "כְּלַפֵּי", "לִפְנִים.", "אָמַר", "רִבִּי", "בָּא.", "וַאֲפִילוּ", "תֵימַר.", "כְּלַפֵּי", "לַחוּץ.", "שַׁנְיָיא", "הִיא", "הִילּוּךְ", "בְּזָר", "וְשַׁנְיָיא", "הִיא", "מֵאֵילָיו.", "אָמַר", "רִבִּי", "זְעוּרָה.", "פְּשִׁיטָא", "יָד", "לֹא", "עָשׂוּ", "אוֹתָהּ", "כְּהִילּוּךְ.", "מַתְנִיתַה", "פְלִיגָא", "עַל", "רִבִּי", "יַנַּאי.", "נִשְׁפַּךְ", "מִן", "הַכְּלִי", "עַל", "הָרִצְפָּה", "וַאֲסָפוֹ", "כָּשֵׁר.", "אָמַר", "רִבִּי", "בֵּיבַי.", "תִּיפְתָּר", "שֶׁהָיָה", "מִתְגַּלְגֵּל", "כְּלַפֵּי", "לִפְנִים.", "אָמַר", "רִבִּי", "בָּא.", "וַאֲפִילוּ", "תֵימַר.", "כְּלַפֵּי", "לַחוּץ.", "שַׁנְיָיה", "הִיא", "הִילּוּךְ", "בְּזָר", "שַׁנְיָיא", "הִיא", "הִילּוּךְ", "מֵאֵילָיו.", "אָמַר", "רִבִּי", "זְעוּרָה.", "פְּשִׁיטַת", "יָד", "עָשׂוּ", "אוֹתָהּ", "כְּהִילּוּךְ.", "מַתְנִיתַה", "פְלִיגָא", "עַל", "רִבִּי", "יַנַּאי.", "נָטַל", "אֶת", "הַמַּחְתָּה", "בִּימִינוֹ", "וְאֶת", "הַכַּף", "בִּשְׂמֹאלוֹ.", "שַׁנְיָיא", "הִיא", "שֶׁאֵינוֹ", "יָכוֹל", "לַעֲשׂוֹתוֹ.", "יִתְלֶה", "אוֹתוֹ", "בִזְרוֹעוֹ.", "אֵינָהּ", "דֶרֶךְ", "כְּבוֹד.", "וְיַחֲלִיף.", "סָבְרִין", "מֵימַר.", "אִם", "הֶחֱלִיף", "פָּסוּל.", "וְיַחְתִּי.", "אִם", "הֶחְתִּי", "מִימִינוֹ", "לִשְׂמֹאלוֹ", "כָּשֵׂר.", "וְאָמַר", "אוֹף", "תַּמָּן.", "וְיַחְתִּי.", "תַּמָּן", "אִם", "הֶחְתִּי", "פָּסוּל.", "[אִם", "הֶחֱלִיף", "פָּסוּל.]", "בְּרַם", "הָכָא", "אִם", "הֶחְתִּי", "כָּשֵׁר.", "אִם", "הֶחֱלִיף", "פָּסוּל."]

def participant (p : Person) : Bool :=
  if p = «hizkiyah-b-hiyya» then decide ((attribution7.drop 3).take 2 = ["חִזְקִיָּה", "אָמַר."]) else
  if p = «rav-zera» then decide ((attribution7.drop 49).take 3 = ["רִבִּי", "זְעוּרָה.", "פְּשִׁיטָא"]) else
  if p = «rav-bivi» then decide ((attribution7.drop 70).take 2 = ["רִבִּי", "בֵּיבַי."]) else
  false

theorem criterion (i o : Prop) :
    (participant «hizkiyah-b-hiyya» = true ∧
     participant «rav-zera» = true ∧
     participant «rav-bivi» = true) ∧
    (test «rabbi-yannai» «rabbi-abba» i o True ∧ ¬test «rabbi-yannai» «rabbi-abba» i o False ↔ o ∧ ¬i) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-yannai»,«rabbi-abba»] at * <;> grind

theorem boundary (i o : Prop) :
    (participant «hizkiyah-b-hiyya» = true ∧
     participant «rav-zera» = true ∧
     participant «rav-bivi» = true) ∧
    ((∀ broad : Prop, test «rabbi-yannai» «rabbi-abba» i o broad) ↔ i ∧ ¬o) := by
  refine ⟨by decide, ?_⟩
  constructor
  · intro h
    have k := h False
    simp [test,«rabbi-yannai»,«rabbi-abba»] at k <;> grind
  · intro h broad
    simp [test,«rabbi-yannai»,«rabbi-abba»] <;> grind

end Talmud.UnassistedMovement
