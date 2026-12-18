import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.HolidayShaving
open Catalog

/- SOURCE: Jerusalem Talmud Moed Katan 3:5:4.
MODELING: Represent Huna's contingent and Yohanan's unconditional permission following the festival. Compare with the reported instruction without assuming its unstated circumstances. -/

def huna (p : Person) (eve : Prop) (allowed : Prop) := p=«rav-huna» ∧ (allowed ↔ eve)

def yohanan (p : Person) (allowed : Prop) := p=«rabbi-yochanan-b-napacha» ∧ allowed

def attribution4 : List String := ["תַּנֵּי.", "זוֹ", "דִבְרֵי", "אַבָּא", "שָׁאוּל.", "רַב", "יְהוּדָה", "בְשֵׁם", "שְׁמוּאֵל", "רִבִּי", "אַבָּהוּ", "בֵשֵׁם", "רִבִּי", "יוֹחָנָן.", "הֲלָכָה", "כְאַבָּא", "שָׁאוּל.", "וְתַנֵּי", "כֵן.", "הֲלָכָה", "כִדְבָרָיו.", "רִבִּי", "בָּא", "בְשֵׁם", "רַב.", "דִּבְרֵי", "אַבָּא", "שָׁאוּל", "בֵּין", "יָמִים", "בֵּין", "גְזֵירוֹת", "בָּטְלוּ.", "אֲבָל", "דִּבְרֵי", "חֲכָמִים", "יָמִים", "בָּטְלוּ", "גְּזֵירוֹת", "לֹא", "בָּטְלוּ.", "מַה", "בֵינֵיהוֹן.", "רַב", "חוּנָה", "אָמַר.", "עֶרֶב", "הָרֶגֶל", "בֵּינֵיהוֹן.", "אִם", "גִּילַּח", "עֶרֶב", "הָרֶגֶל", "יְגַלַּח", "אַחַר", "הָרֶגֶל.", "אִם", "לֹא", "גִילַּח", "עֶרֶב", "הָרֶגֶל", "אַל", "יְגַלַּח", "אַחַר", "הָרֶגֶל.", "רִבִּי", "יוֹחָנָן", "אָמַר.", "אַף", "עַל", "פִּי", "שֶׁלֹּא", "גִילַּח", "עֶרֶב", "הָרֶגֶל", "יְגַלַּח", "לְאַחַר", "הָרֶגֶל.", "רִבִּי", "לָעְזָר", "הוֹרִי", "לְרִבִּי", "שִׁמְעוֹן", "בַּר", "בָּא", "לְגַלֵּחַ", "לְאַחַר", "הָרֶגֶל.", "וְלֹא", "יָדְעִין", "אִי", "כְהָדָא", "דְאַבָּא", "שָׁאוּל", "וְאִין", "כְּהָדָא", "דְרַבָּנִן", "דִּבְרֵי", "הַכֹּל."]

def participant (p : Person) : Bool :=
  if p = «abba-shaul» then decide ((attribution4.drop 2).take 3 = ["דִבְרֵי", "אַבָּא", "שָׁאוּל."]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution4.drop 5).take 2 = ["רַב", "יְהוּדָה"]) else
  if p = «shmuel-(amora)» then decide ((attribution4.drop 7).take 2 = ["בְשֵׁם", "שְׁמוּאֵל"]) else
  if p = «rabbi-abahu» then decide ((attribution4.drop 9).take 2 = ["רִבִּי", "אַבָּהוּ"]) else
  if p = «rabbi-abba» then decide ((attribution4.drop 21).take 2 = ["רִבִּי", "בָּא"]) else
  if p = «rav» then decide ((attribution4.drop 23).take 2 = ["בְשֵׁם", "רַב."]) else
  if p = «rabbi-elazar-b-pedat» then decide ((attribution4.drop 78).take 2 = ["רִבִּי", "לָעְזָר"]) else
  if p = «rabbi-shimon-b-abba» then decide ((attribution4.drop 81).take 4 = ["לְרִבִּי", "שִׁמְעוֹן", "בַּר", "בָּא"]) else
  false

theorem whenThePrecedentSelects (eve : Prop) (allowed : Prop) : (participant «abba-shaul» = true ∧
     participant «rav-yehudah-b-yechezkel» = true ∧
     participant «shmuel-(amora)» = true ∧
     participant «rabbi-abahu» = true ∧
     participant «rabbi-abba» = true ∧
     participant «rav» = true ∧
     participant «rabbi-elazar-b-pedat» = true ∧
     participant «rabbi-shimon-b-abba» = true) ∧
    (yohanan «rabbi-yochanan-b-napacha» allowed ∧ ¬huna «rav-huna» eve allowed ↔ allowed ∧ ¬eve) := by
  refine ⟨by decide, ?_⟩
  unfold huna yohanan at *
  grind

theorem positiveEvidenceUnderUncertainty (eve : Prop) (allowed : Prop) : (participant «abba-shaul» = true ∧
     participant «rav-yehudah-b-yechezkel» = true ∧
     participant «shmuel-(amora)» = true ∧
     participant «rabbi-abahu» = true ∧
     participant «rabbi-abba» = true ∧
     participant «rav» = true ∧
     participant «rabbi-elazar-b-pedat» = true ∧
     participant «rabbi-shimon-b-abba» = true) ∧
    (yohanan «rabbi-yochanan-b-napacha» allowed → ¬(huna «rav-huna» True allowed ∧ huna «rav-huna» False allowed) ∧ (huna «rav-huna» eve allowed ↔ eve)) := by
  refine ⟨by decide, ?_⟩
  unfold huna yohanan at *
  grind

end Talmud.HolidayShaving
