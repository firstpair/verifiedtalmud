import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.StoveVersions
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 3:1:2.
MODELING: Compare retention on the prepared stove in Meir’s and Judah’s versions. False dish denotes hot water only. -/

def meir (p : Person) (hillelSchool : Prop) (dish : Prop) := p=«rabbi-meir» ∧ hillelSchool ∧ ¬dish

def judah (p : Person) (hillelSchool : Prop) (dish : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (hillelSchool ∨ ¬dish)

def attribution2 : List String := ["הלכה:", "כִּירָה", "שֶׁהִסִּיקוּהָ", "כול׳.", "כֵּינִי", "מַתְנִיתָא.", "מְקַיְימִין", "עָלֶיהָ", "תַבְשִׁיל.", "מַתְנִיתָא", "דְרִבִּי", "יוּדָה.", "דְּתַנְיָא.", "הָיוּ", "שְׁתֵּי", "כִירַיִים", "מַתְאִימוֹת.", "אַחַת", "גְּרוּפָה", "וּקְטוּמָה.", "וְאַחַת", "לֹא", "גְרוּפָה", "וְלֹא", "קְטוּמָה.", "מְקַיְימִין", "עַל", "הַגְּרוּפָה", "וְעַל", "הַקְּטוּמָה.", "מַה", "מְקַיְימִין", "עָלֶיהָ.", "בֵּית", "שַׁמַּי", "אוֹמְרִין.", "אֵין", "מְקַיְימִין", "עָלֶיהָ", "כְּלוּם.", "וּבֵית", "הִלֵּל", "אוֹמְרִין.", "חַמִּין", "אֲבָל", "לֹא", "תַבְשִׁיל.", "הֶעֱבִיר", "אֶת", "הַמֵּיחָם.", "הַכֹּל", "מוֹדִין", "שֶׁלֹּא", "יַחֲזִיר.", "דִּבְרֵי", "רִבִּי", "מֵאִיר.", "רִבִּי", "יְהוּדָה", "אוֹמֵר.", "בֵּית", "שַׁמַּי", "אוֹמְרִין.", "חַמִּין", "אֲבָל", "לֹא", "תַבְשִׁיל.", "וּבֵית", "הִלֵּל", "אוֹמְרִין.", "חַמִּין", "וְתַבְשִׁיל.", "הֶעֱבִיר", "אֶת", "הַמֵּיחָם", "בֵּית", "שַׁמַּי", "אוֹמְרִין.", "לֹא", "יַחֲזִיר.", "וּבֵית", "הִלֵּל", "אוֹמְרִין.", "יַחֲזִיר."]

def participant (p : Person) : Bool :=
  if p = «shammai» then decide ((attribution2.drop 33).take 4 = ["בֵּית", "שַׁמַּי", "אוֹמְרִין.", "אֵין"]) else
  if p = «hillel» then decide ((attribution2.drop 80).take 4 = ["וּבֵית", "הִלֵּל", "אוֹמְרִין.", "יַחֲזִיר."]) else
  false

theorem addedPermissions (hillelSchool : Prop) (dish : Prop) : (participant «shammai» = true ∧
     participant «hillel» = true) ∧
    (judah «rabbi-yehudah-b-ilai» hillelSchool dish ∧ ¬meir «rabbi-meir» hillelSchool dish ↔ (hillelSchool ↔ dish)) := by
  refine ⟨by decide, ?_⟩
  unfold meir judah at *
  grind

theorem overlap (hillelSchool : Prop) (dish : Prop) : (participant «shammai» = true ∧
     participant «hillel» = true) ∧
    (meir «rabbi-meir» hillelSchool dish ∧ judah «rabbi-yehudah-b-ilai» hillelSchool dish ↔ hillelSchool ∧ ¬dish) := by
  refine ⟨by decide, ?_⟩
  unfold meir judah at *
  grind

end Talmud.StoveVersions
