import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ApproachAnalogy
open Catalog

/- SOURCE: Jerusalem Talmud Sanhedrin 7:7:4.
MODELING: Zeira’s textual distinction tested against the objection. Model Abbahu’s approach linkage as supplying the missing connection, not as literal identical wording. -/

def gap (p : Person) (explicitKin : Prop) := p=«rav-zera» ∧ ¬explicitKin

def unresolved (p : Person) (explicitKin : Prop) (linked : Prop) := p=«rabbi-abahu» ∧ ¬(explicitKin ∨ linked)

def attribution4 : List String := ["רִבִּי", "בּוּן", "בַּר", "חִיָיה", "בְעָא", "מֵרִבִּי", "זְעִירָא.", "מָה", "רָאָה", "רִבִּי", "יִשְׁמָעֵאל", "וְרִבִּי", "עֲקִיבָה", "לֵיחָלֵק", "בִּזְכוּר", "וּבִבְהֵמָה", "וּבִשְׁאָר", "כָּל", "הָעֲרָיוֹת", "לֹא", "נֶחְלְקוּ.", "אָמַר", "לֵיהּ.", "שֶׁבְּכָל", "הָעֲרָיוֹת", "כָּתוּב", "בָּהֶן", "שְׁאֵר", "בָּשָׂר", "וְאֵילּוּ", "אֵין", "כָּתוּב", "בָּהֶן", "שְׁאֵר", "בָּשָׂר.", "הָתִיבוּן.", "הֲרֵי", "נִידָּה", "אֵין", "כָּתוּב", "בָּהּ", "שְׁאֵר", "בָּשָׂר", "וְנֶחְלְקוּ", "עָלֶיהָ.", "רִבִּי", "יִרְמְיָה", "בְשֵׁם", "רִבִּי", "אַבָּהוּ.", "מִכֵּיוָן", "דִּכְתִיב", "קְרֵיבָה", "קְרֵיבָה.", "כְּמִי", "שֶׁכּוּלְּהֶם", "כָּאן", "וְכוּלְּהֶם", "כָּאן.", "רִבִּי", "חִיָיא", "בַּר", "אָדָא", "בְשֵׁם", "רִבִּי", "חֲנִינָה.", "וְאֶל", "אִשָּׁה", "בְּנִידַּת", "טוּמְאָתָהּ", "לֹא", "תִקְרַב", "לְגַלּוֹת", "עֶרְוָתָהּ.", "אָמַר", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן.", "הִיא", "בַּל", "תִקְרַב", "הִיא", "בַּל", "תְגַלֶּה."]

def participant (p : Person) : Bool :=
  if p = «rebbi-abun-b-rebbi-hiyya» then decide ((attribution4.drop 0).take 4 = ["רִבִּי", "בּוּן", "בַּר", "חִיָיה"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((attribution4.drop 9).take 2 = ["רִבִּי", "יִשְׁמָעֵאל"]) else
  if p = «rabbi-akiva» then decide ((attribution4.drop 11).take 2 = ["וְרִבִּי", "עֲקִיבָה"]) else
  if p = «rabbi-yirmeyah» then decide ((attribution4.drop 45).take 2 = ["רִבִּי", "יִרְמְיָה"]) else
  if p = «rebbi-hiyya-b-ada» then decide ((attribution4.drop 59).take 4 = ["רִבִּי", "חִיָיא", "בַּר", "אָדָא"]) else
  if p = «rabbi-chanina-b-chama» then decide ((attribution4.drop 64).take 2 = ["רִבִּי", "חֲנִינָה."]) else
  if p = «rebbi-yose-b-rebbu-abun» then decide ((attribution4.drop 75).take 4 = ["רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן."]) else
  false

theorem reachOfAnswer (explicitKin : Prop) (linked : Prop) : (participant «rebbi-abun-b-rebbi-hiyya» = true ∧
     participant «rabbi-yishmael-b-elisha» = true ∧
     participant «rabbi-akiva» = true ∧
     participant «rabbi-yirmeyah» = true ∧
     participant «rebbi-hiyya-b-ada» = true ∧
     participant «rabbi-chanina-b-chama» = true ∧
     participant «rebbi-yose-b-rebbu-abun» = true) ∧
    (gap «rav-zera» explicitKin ∧ ¬unresolved «rabbi-abahu» explicitKin linked ↔ ¬explicitKin ∧ linked) := by
  refine ⟨by decide, ?_⟩
  unfold gap unresolved at *
  grind

theorem residualCases (explicitKin : Prop) (linked : Prop) : (participant «rebbi-abun-b-rebbi-hiyya» = true ∧
     participant «rabbi-yishmael-b-elisha» = true ∧
     participant «rabbi-akiva» = true ∧
     participant «rabbi-yirmeyah» = true ∧
     participant «rebbi-hiyya-b-ada» = true ∧
     participant «rabbi-chanina-b-chama» = true ∧
     participant «rebbi-yose-b-rebbu-abun» = true) ∧
    (unresolved «rabbi-abahu» explicitKin linked → gap «rav-zera» explicitKin ∧ ¬linked) := by
  refine ⟨by decide, ?_⟩
  unfold gap unresolved at *
  grind

end Talmud.ApproachAnalogy
