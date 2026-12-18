import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.SabbathMourningActs
open Catalog

/- SOURCE: Jerusalem Talmud Moed Katan 3:5:19.
MODELING: Compare the reported obligations only. Treat reshut as outside the obligatory list and make no inference about practical permission. -/

def full (p : Person) (head : Prop) (tear : Prop) (couch : Prop) := p=«shmuel-(amora)» ∧ head ∧ tear ∧ couch

def shortList (p : Person) (tear : Prop) (couch : Prop) := p=rav ∧ tear ∧ couch

def attribution19 : List String := ["שְׁמוּאֵל", "אָמַר.", "פח״ז", "חוֹבָה.", "נת״ר", "רְשׁוּת.", "פְּרִיעַת", "רֹאשׁ", "חֲזִירַת", "קֶרַע", "זְקִיפַת", "הַמִּיטָּה", "חוֹבָה.", "נְעִילַת", "סַנְדָּל", "תַּשְׁמִישׁ", "הַמִּיטָּה", "רְחִיצָה", "רְשׁוּת.", "חַד", "תַּלְמִיד", "מִן", "דִּשְׁמוּאֵל", "שִׁימֵּשׁ", "מִיטָּתוֹ.", "שָׁמַע", "שְׁמוּאֵל", "וְאִיקְפִּד", "עָלוֹי", "וָמִית.", "אֲמַר.", "לַהֲלָכָה", "אִיתְאֲמָרַת.", "דִּילְמָא", "לְמַעֲשֶׂה.", "רַב", "אָמַר.", "ח״ז", "חוֹבָה.", "פ״ן", "רְשׁוּת.", "חֲזִירַת", "קֶרַע", "זְקִיפַת", "הַמִּיטָּה", "חוֹבָה.", "פְּרִיעַת", "רֹאשׁ", "נְעִילַת", "סַנְדָּל", "רְשׁוּת.", "תְּרֵין", "בְּנוֹי", "דְּרִבִּי", "נַפְקוּן.", "חַד", "רֵישֵׁיהּ", "מְגַלֵּי", "וּשְׁלִיח", "סַנְדָּלוֹי.", "וְחַד", "רֵישֵׁיהּ", "מְכַסֵּי", "וּלְבִישׁ", "סַנְדָּלוֹי.", "רִבִּי", "יוֹנָה", "סְלַק", "לְגַבֵּי", "רִבִּי", "גוֹרְיוֹן.", "נְפַק", "לְגַבֵּיהּ", "לְבִישׁ", "סַנְדָּלוֹי.", "אֲמַר", "לֵיהּ.", "מָה", "אַתְּ", "סְבַר", "דְּיַלְפִינָן", "עוֹבְדָא", "מִינָךְ.", "לָא", "יָלְפִין", "עוֹבְדָא", "מִן", "בַּר", "נַשׁ", "זְעִיר."]

def participant (p : Person) : Bool :=
  if p = «rabi» then decide ((attribution19.drop 52).take 2 = ["בְּנוֹי", "דְּרִבִּי"]) else
  if p = «rabbi-yonah» then decide ((attribution19.drop 65).take 2 = ["רִבִּי", "יוֹנָה"]) else
  if p = «rebbi-gorion» then decide ((attribution19.drop 69).take 2 = ["רִבִּי", "גוֹרְיוֹן."]) else
  false

theorem commonDuties (head : Prop) (tear : Prop) (couch : Prop) : (participant «rabi» = true ∧
     participant «rabbi-yonah» = true ∧
     participant «rebbi-gorion» = true) ∧
    (full «shmuel-(amora)» head tear couch → shortList rav tear couch) := by
  refine ⟨by decide, ?_⟩
  unfold full shortList at *
  grind

theorem separatingObservance (head : Prop) (tear : Prop) (couch : Prop) : (participant «rabi» = true ∧
     participant «rabbi-yonah» = true ∧
     participant «rebbi-gorion» = true) ∧
    (shortList rav tear couch ∧ ¬full «shmuel-(amora)» head tear couch ↔ ¬head ∧ tear ∧ couch) := by
  refine ⟨by decide, ?_⟩
  unfold full shortList at *
  grind

end Talmud.SabbathMourningActs
