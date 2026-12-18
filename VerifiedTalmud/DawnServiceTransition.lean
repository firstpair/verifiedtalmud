import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yoma 2:1:10. Rabbi distinguishes the overnight transition and Rabbi Elazar son of Rabbi Shimon distinguishes continuing service from a fresh start.
MODEL: Compare a night-to-day transition only. Assume renewed sanctification is required at a new start and the second report preserves continuous subsidiary service.
-/
namespace Talmud.DawnServiceTransition
open Catalog

def test (v : Person) (c s : Prop) := v=«rabi» ∧ s ∨ v=«rabbi-elazar-b-shimon» ∧ (s ↔ ¬c)

def attribution10 : List String := ["אָמַר", "רִבִּי", "יוֹחָנָן.", "תְּרוּמַת", "הַדֶּשֶׁן", "תְּחִילַּת", "עֲבוֹדָה", "שֶׁלְמָחָר", "הִיא.", "וְצָרִיךְ", "לְקַדֵּשׁ", "יָדָיו", "וְרַגְלָיו", "מִן", "הַכִּיּוֹר", "הַמְשׁוּקָּע", "בַמַּיִם.", "רִבִּי", "חִיָיה", "בַּר", "יוֹסֵף", "אָמַר.", "מִכֵּיוָן", "שֶׁמָּסַר", "יוֹם", "לַלַּיְלָה", "דַּייוֹ.", "חֲבֵרָיָיא", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "מִשֶּׁהוּא", "מַגְבִּיהוֹ", "הוּא", "מַשְׁקִיעוֹ.", "מַתְנִיתָה", "פְלִיגָא", "עַל", "רִבִּי", "חִיָיה", "בַּר", "יוֹסֵף.", "קִידֵּשׁ", "יָדָיו", "וְרַגְלָיו", "בַּיּוֹם", "אֵינוֹ", "צָרִיךְ", "לְקַדְּשָׁן", "בַּלַּיְלָה.", "בַּלַּיְלָה", "צָרִיךְ", "לְקַדְּשָׁן", "בַּיּוֹם.", "דִּבְרֵי", "רִבִּי.", "רִבִּי", "לָעְזָר", "בֵּירִבִּי", "שִׁמְעוֹן", "אוֹמֵר.", "אֲפִילוּ", "עָסוּק", "בָּעֲבוֹדָה", "כָּל", "שְׁלֹשָׁה", "אֵינוֹ", "צָרִיךְ", "לְקַדֵּשׁ", "יָדָיו", "וְרַגְלָיו.", "שֶׁאֵין", "הַלִּינָּה", "פוֹסֶלֶת", "בַּיָּדַיִם", "בִּשְׁיֵרֵי", "עֲבוֹדוֹת.", "אֲבָל", "בַּתְּחִילַּת", "עֲבוֹדוֹת", "צָרִיךְ."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution10.drop 0).take 3 = ["אָמַר", "רִבִּי", "יוֹחָנָן."]) else
  if p = «rav-hiyya-b-yosef» then decide ((attribution10.drop 17).take 5 = ["רִבִּי", "חִיָיה", "בַּר", "יוֹסֵף", "אָמַר."]) else
  false

theorem criterion (c s : Prop) :
    (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rav-hiyya-b-yosef» = true) ∧
    (test «rabi» c s ∧ test «rabbi-elazar-b-shimon» c s ↔ ¬c ∧ s) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabi»,«rabbi-elazar-b-shimon»] at * <;> grind

theorem boundary (c s : Prop) (q : test «rabbi-elazar-b-shimon» c s) :
    (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rav-hiyya-b-yosef» = true) ∧
    (test «rabi» c (¬s) ↔ c) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabi»,«rabbi-elazar-b-shimon»] at * <;> grind

end Talmud.DawnServiceTransition
