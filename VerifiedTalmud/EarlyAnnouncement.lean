import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 4:1:2. Rabbi Yoḥanan’s announcement concern is contrasted with the requirement of present eligibility for levirate marriage.
MODEL: Compare the independent grounds against immediate ḥalitza within the waiting period. No decision outside that setting.
-/
namespace Talmud.EarlyAnnouncement
open Catalog

def test (v : Person) (publicNotice : Prop) := v=«rabbi-yochanan-b-napacha» ∧ ¬publicNotice

def attribution2 : List String := ["הלכה:", "הַחוֹלֵץ", "לִיבִמְתּוֹ", "וְנִמְצֵאת", "מְעוּבֶּרֶת", "כול׳.", "בְּשֶׁעָבַר.", "הָא", "כַתְּחִילָּה", "לֹא.", "דֵי", "מַתְנִיתָא", "הַיְּבָמָה", "לֹא", "תַחֲלוֹץ", "וְלֹא", "תִתְיַבֵּם", "עַד", "שֶׁיְּהֵא", "לָהּ", "שְׁלֹשָׁה", "חֳדָשִּׁים.", "וְתַחֲלוֹץ", "מִיָּד.", "מַה", "נַפְשֵׁךְ.", "אִם", "בֶּן", "קַיָימָא", "הוּא", "לֹא", "נָגְעָה", "בָהּ", "חֲלִיצָה.", "אִם", "אֵינוֹ", "בֶּן", "קַיָימָא", "הוּא", "הֲרֵי", "חֲלִיצָתָהּ", "בְּיָדָהּ.", "רִבִּי", "זְעִירָה", "רִבִּי", "חִיָיה", "בְשֵׁם", "רִבִּי", "בּוּן", "בְּשֵּׁם", "רִבִּי", "יוֹחָנָן.", "שֶׁלֹּא", "תְהֵא", "צְרִיכָה", "כְרוּז", "לִכְהוּנָּה.", "רִבִּי", "בָּא", "רִבִּי", "יַעֲקֹב", "בַּר", "אִידִי", "בְשֵׁם", "רִבִּי", "הוֹשַׁעְיָה.", "שֶׁלֹּא", "תְהֵא", "צְרִיכָה", "כְרוּז", "לִכְהוּנָּה.", "תַּנֵּי", "רִבִּי", "הוֹשַׁעְיָה.", "מֵאֵן", "יְבָמִי.", "אֶת", "שֶׁאוֹמְרִין", "לוֹ.", "יַיבֵּם.", "אוֹמְרִים", "לוֹ.", "חֲלוֹץ.", "וְאֶת", "שֶׁאֵין", "אוֹמְרִים", "לוֹ.", "יַיבֵּם.", "אֵין", "אוֹמְרִים", "לוֹ.", "חֲלוֹץ.", "מַה", "נְפַק", "מִן", "בֵּינֵיהוֹן.", "הָיְתָה", "כְשֵׁירֵה", "וְנִתְחַלְּלָה.", "כְּגוֹן", "אַלְמָנָה", "לְכֹהֵן", "גָּדוֹל", "וּגְרוּשָׁה", "וַחֲלוּצָה", "לְכֹהֵן", "הֶדְיוֹט.", "מָאן", "דְּאָמַר.", "שֶׁלֹּא", "תְהֵא", "צְרִיכָה", "כְרוּז", "לִכְהוּנָּה.", "וְזוּ", "הוֹאִיל", "וְאֵינָהּ", "צרִיכָה", "כְּרוּז", "לִכְהוּנָּה", "חוֹלֶצֶת.", "מָאן", "דְּאָמַר.", "אֶת", "שֶׁאוֹמְרִים", "לוֹ", "יַיבֵּם.", "אוֹמְרִים", "לוֹ.", "חֲלוֹץ."]

def participant (p : Person) : Bool :=
  if p = «rav-zera» then decide ((attribution2.drop 42).take 2 = ["רִבִּי", "זְעִירָה"]) else
  if p = «rabbi-chiyya» then decide ((attribution2.drop 44).take 2 = ["רִבִּי", "חִיָיה"]) else
  if p = «rabbi-abun-jerusalem» then decide ((attribution2.drop 47).take 2 = ["רִבִּי", "בּוּן"]) else
  if p = «rabbi-abba» then decide ((attribution2.drop 57).take 2 = ["רִבִּי", "בָּא"]) else
  if p = «rabbi-yaakov-b-idi» then decide ((attribution2.drop 59).take 4 = ["רִבִּי", "יַעֲקֹב", "בַּר", "אִידִי"]) else
  if p = «rabbi-oshaya» then decide ((attribution2.drop 63).take 3 = ["בְשֵׁם", "רִבִּי", "הוֹשַׁעְיָה."]) else
  false

theorem contrast (p e : Prop) :
    (participant «rav-zera» = true ∧
     participant «rabbi-chiyya» = true ∧
     participant «rabbi-abun-jerusalem» = true ∧
     participant «rabbi-abba» = true ∧
     participant «rabbi-yaakov-b-idi» = true ∧
     participant «rabbi-oshaya» = true) ∧
    (test «rabbi-yochanan-b-napacha» p ∧ ¬e ↔ ¬p ∧ ¬e) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem reverse (p e : Prop) :
    (participant «rav-zera» = true ∧
     participant «rabbi-chiyya» = true ∧
     participant «rabbi-abun-jerusalem» = true ∧
     participant «rabbi-abba» = true ∧
     participant «rabbi-yaakov-b-idi» = true ∧
     participant «rabbi-oshaya» = true) ∧
    ((test «rabbi-yochanan-b-napacha» p ↔ e) ↔ (p ↔ ¬e)) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.EarlyAnnouncement
