import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Eruvin 6:4:5. Justus ben Simon reports Boethos' distinction
in answer to Yohanan's comparison of homes and inns.
MODEL: compare obstacles to leasing. Lack of an obstacle is not a
positive ruling on other conditions.
-/
namespace Talmud.InnRights
open Catalog

def distinction (reporter source : Person) (share evict home : Prop) :=
  reporter = «rebbi-justus-b-rebbi-simon» ∧ source = «rebbi-boethos» ∧
    share ∧ (evict ↔ ¬home)

def obstacle (teacher : Person) (evict : Prop) :=
  teacher = «rabbi-shimon-b-lakish» ∧ evict

def attribution5 : List String := ["רִבִּי", "בָּא", "בָּעֵי.", "אַף", "לְעִנְיָין", "מְחִיצוֹת", "כֵּן.", "הֵיךְ", "עֲבִידָא.", "הָיוּ", "שְׁנַיִם", "וְעִירְבוּ", "עֵירוּב", "אֶחָד.", "וּבָא", "הַגוֹי", "וְהוֹסִיף.", "כְּבָר", "נִכְנְסָה", "שַׁבָּת", "בְּאִיסּוּר.", "הָיוּ", "שְׁלֹשָׁה", "וְעִירְבוּ", "שְׁנֵי", "עֵירוּבִין.", "וּבָא", "הַגּוֹי", "וּפָחַת.", "כְּבָר", "נִכְנְסָה", "שַׁבָּת", "בְּהֵיתֵר.", "חֵיילֵיהּ", "דְּרִבִּי", "בָּא", "מִן", "הָדָא.", "כָּל", "שַׁבָּת", "שֶׁנִּכְנְסָה", "בְּהֵיתֵר", "מוּתָּר.", "בְּאִיסּוּר", "אָסוּר.", "חוּץ", "מִן", "הַמְבַטֵּל", "רְשׁוּת.", "וָמַר.", "חוּץ", "מִן", "הַמְבַטֵּל", "וּמִן", "הַמַּשְׂכִּיר.", "מְהוּ", "לשְׂכּוֹר", "רשׁוּת", "מִן", "הַפּוּנְדִּיק.", "רִבִּי", "חִינְנָה", "וְרִבִּי", "יוֹנָתָן", "סָלְקוֹן", "לְחַמְתָּה", "דְגָדֵר.", "אָמְרִין.", "נַמְתִּין", "עַד", "שֶׁיָּבוֹאוּ", "זִקְנֵי", "הַדָּרוֹם", "לְכָאן.", "אֲתַא", "רִבִּי", "(פַּרס)", "[נָתָן]", "דְּרוֹמָה", "וְשָׁאֲלוּן", "לֵיהּ", "וְשָׁרָא.", "שָׁמַע", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "וְאָמַר.", "מֵאַחַר", "שֶׁהַגּוֹי", "בָּא", "וּמוֹצִיאָנִי", "לֹא", "עָשִׂינוּ", "כְּלוּם.", "שִׁמְעוֹן", "בַּר", "בָּא", "אָמַר.", "רִבִּי", "יוֹחָנָן", "בָּעֵי.", "מֵעַתָּה", "אֵין", "בָּתֵּינוּ", "שֶׁלָּנוּ.", "רִבִּי", "יוּסְטִי", "בֵּירִבִּי", "סִימוֹן", "בְשֵׁם", "רִבִּי", "בֵּייתוֹס.", "אֵין", "בָּתֵּינוּ", "שֶׁלָּנוּ", "לְדוּר", "עִמָּנוּ.", "הָא", "לָצֵאת", "אֵין", "מוֹצִיאִין", "אוֹתָנוּ.", "וֹבְפוּנְדָּק", "מוֹצִיאִין", "אוֹתָנוּ."]

def participant (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((attribution5.drop 0).take 3 = ["רִבִּי", "בָּא", "בָּעֵי."]) else
  if p = «hinena-eruvin-gader» then decide ((attribution5.drop 60).take 2 = ["רִבִּי", "חִינְנָה"]) else
  if p = «rabbi-yonatan» then decide ((attribution5.drop 62).take 2 = ["וְרִבִּי", "יוֹנָתָן"]) else
  if p = «nathan-the-southerner» then decide ((attribution5.drop 75).take 4 = ["רִבִּי", "(פַּרס)", "[נָתָן]", "דְּרוֹמָה"]) else
  if p = «rabbi-shimon-b-abba» then decide ((attribution5.drop 95).take 3 = ["שִׁמְעוֹן", "בַּר", "בָּא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution5.drop 99).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  false

theorem sharedOccupancy (e s h : Prop)
    (witness : distinction «rebbi-justus-b-rebbi-simon» «rebbi-boethos» s e h) :
    (participant «rabbi-abba» = true ∧
     participant «hinena-eruvin-gader» = true ∧
     participant «rabbi-yonatan» = true ∧
     participant «nathan-the-southerner» = true ∧
     participant «rabbi-shimon-b-abba» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    ((s ∧ ¬obstacle «rabbi-shimon-b-lakish» e) ↔ h) := by
  refine ⟨by decide, ?_⟩
  simp [obstacle,witness.2.2.1,witness.2.2.2]

theorem sharingCannotDecide :
    (participant «rabbi-abba» = true ∧
     participant «hinena-eruvin-gader» = true ∧
     participant «rabbi-yonatan» = true ∧
     participant «nathan-the-southerner» = true ∧
     participant «rabbi-shimon-b-abba» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    (¬∃ f : Prop → Prop, ∀ e s h,
      distinction «rebbi-justus-b-rebbi-simon» «rebbi-boethos» s e h →
        (f s ↔ obstacle «rabbi-shimon-b-lakish» e)) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨f,r⟩
  have house := r False True True (by simp [distinction])
  have inn := r True True False (by simp [distinction])
  simp [obstacle] at house inn
  exact house inn

theorem missingPremise (h : Prop) :
    (participant «rabbi-abba» = true ∧
     participant «hinena-eruvin-gader» = true ∧
     participant «rabbi-yonatan» = true ∧
     participant «nathan-the-southerner» = true ∧
     participant «rabbi-shimon-b-abba» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    ((∃ s e, distinction «rebbi-justus-b-rebbi-simon» «rebbi-boethos» s e h ∧
      s ∧ ¬obstacle «rabbi-shimon-b-lakish» e) ↔ h) := by
  refine ⟨by decide, ?_⟩
  constructor
  · rintro ⟨s,e,d,x⟩
    exact (sharedOccupancy _ _ _ d).2.mp x
  · intro home
    exact ⟨True,False,by simp [distinction,obstacle,home]⟩

end Talmud.InnRights
