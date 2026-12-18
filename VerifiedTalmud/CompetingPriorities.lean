import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.CompetingPriorities
open Catalog

/- SOURCE: Jerusalem Talmud Terumot 3:1:5.
MODELING: The two general preference maxims can compete in a binary case. Test why a specific direction from Yohanan would matter. Treat applicability as hypothetical. -/

def priority (p : Person) (rabbiApplies : Prop) (chooseRabbi : Prop) := p=rabi ∧ (rabbiApplies → chooseRabbi)

def competing (p : Person) (yoseApplies : Prop) (chooseRabbi : Prop) := p=«rabbi-yose-b-chalafta» ∧ (yoseApplies → ¬chooseRabbi)

def attribution5 : List String := ["רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא", "בְשֵׁם", "רִבִּי", "יוֹחָנָן", "הֲלָכָה", "כְדִבְרֵי", "רִבִּי.", "רִבִּי", "חִיָיה", "בְשֵׁם", "דְּרִבִּי", "יוֹחָנָן", "דְּרִבִּי", "הִיא.", "רִבִּי", "בָּא", "בַּר", "כֹּהֵן", "בְּעָא", "קוֹמֵי", "רִבִּי", "יוֹסֵי", "לֹא", "כֵן", "אָמַר", "רִבִּי", "חִיָיה", "בְשֵׁם", "רִבִּי", "יוֹחָנָן", "רִבִּי", "וַחֲבֵירָיו", "הֲלָכָה", "כְרִבִּי.", "וְאָמַר", "רִבִּי", "יוֹנָה", "וַאֲפִילוּ", "רִבִּי", "אֵצֶל", "רִבִּי", "לָעְזָר", "בֵּי", "רִבִּי", "שִׁמְעוֹן.", "אָמַר", "לֵיהּ", "בְּגִין", "דְּתַנֵּי", "לָהּ", "רִבִּי", "יִשְׁמָעֵאל", "בֵּי", "רִבִּי", "יוֹסֵי", "בְשֵׁם", "אָבִיו", "וְאָמַר", "רִבִּי", "יוֹסֵי", "בְשֵׁם", "רִבִּי", "יוֹחָנָן", "רִבִּי", "יוֹסֵי", "וַחֲבֵירָיו", "הֲלָכָה", "כְרִבִּי", "יוֹסֵי", "מְחֲבֵירָיו", "דְּלֹא", "תִיסְבּוֹר", "לְמֵימָר", "אוּף", "הָכָא", "כֵן", "לָכֵן", "צְרִיכָה", "מֵימַר", "הֲלָכָה", "כְרִבִּי."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yaakov-b-acha» then decide ((attribution5.drop 0).take 4 = ["רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution5.drop 4).take 4 = ["בְשֵׁם", "רִבִּי", "יוֹחָנָן", "הֲלָכָה"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((attribution5.drop 10).take 4 = ["רִבִּי", "חִיָיה", "בְשֵׁם", "דְּרִבִּי"]) else
  if p = «rebbi-abba-b-cohen» then decide ((attribution5.drop 17).take 4 = ["רִבִּי", "בָּא", "בַּר", "כֹּהֵן"]) else
  if p = «rabbi-yose-b-zevida» then decide ((attribution5.drop 22).take 3 = ["קוֹמֵי", "רִבִּי", "יוֹסֵי"]) else
  if p = «rabbi-yonah» then decide ((attribution5.drop 38).take 2 = ["רִבִּי", "יוֹנָה"]) else
  if p = «rabbi-elazar-b-shimon» then decide ((attribution5.drop 43).take 5 = ["רִבִּי", "לָעְזָר", "בֵּי", "רִבִּי", "שִׁמְעוֹן."]) else
  if p = «rabbi-yishmael-b-yose» then decide ((attribution5.drop 53).take 5 = ["רִבִּי", "יִשְׁמָעֵאל", "בֵּי", "רִבִּי", "יוֹסֵי"]) else
  false

theorem noJointApplication (rabbiApplies : Prop) (yoseApplies : Prop) (chooseRabbi : Prop) : (participant «rabbi-yaakov-b-acha» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-chiyya-b-abba» = true ∧
     participant «rebbi-abba-b-cohen» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «rabbi-yonah» = true ∧
     participant «rabbi-elazar-b-shimon» = true ∧
     participant «rabbi-yishmael-b-yose» = true) ∧
    (priority rabi rabbiApplies chooseRabbi → competing «rabbi-yose-b-chalafta» yoseApplies chooseRabbi → ¬(rabbiApplies ∧ yoseApplies)) := by
  refine ⟨by decide, ?_⟩
  unfold priority competing at *
  grind

theorem specificResolution (yoseApplies : Prop) (chooseRabbi : Prop) : (participant «rabbi-yaakov-b-acha» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-chiyya-b-abba» = true ∧
     participant «rebbi-abba-b-cohen» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «rabbi-yonah» = true ∧
     participant «rabbi-elazar-b-shimon» = true ∧
     participant «rabbi-yishmael-b-yose» = true) ∧
    (chooseRabbi → (competing «rabbi-yose-b-chalafta» yoseApplies chooseRabbi ↔ ¬yoseApplies)) := by
  refine ⟨by decide, ?_⟩
  unfold competing at *
  grind

end Talmud.CompetingPriorities
