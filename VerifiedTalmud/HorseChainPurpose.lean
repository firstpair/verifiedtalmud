import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.HorseChainPurpose
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 5:1:6.
MODELING: Separate the proposed functional resolution of the ornament objection and the comparison with Shimon on a possible groove. Ignore other conditions of use. -/

def functionTest (decorative : Prop) (leads : Prop) := ¬decorative ∨ leads

def strict (decorative : Prop) (leads : Prop) (groove : Prop) (usable : Prop) := usable ↔ (¬decorative ∨ leads) ∧ ¬groove

def analogy (p : Person) (decorative : Prop) (leads : Prop) (usable : Prop) := p=«shimon-bar-yochai» ∧ (usable ↔ ¬decorative ∨ leads)

def attribution6 : List String := ["הַסּוּס", "בַּשֵׁיר.", "וְלֹא", "כֵן", "תַּנֵּי.", "כָּל", "תַּכְשִׁיטֵי", "אָדָם", "טְמֵאִין", "וְתַכְשִׁיטֵי", "בְהֵמָה", "טְהוֹרִין.", "תִּיפְתָּר", "בָּעֲשׂוּיִין", "לְהַנּוֹתָן.", "וְאֵינוֹ", "עוֹשֶׂה", "חֶרֶץ.", "אֶלָּא", "כְּרִבִּי", "שִׁמְעוֹן.", "דְּתַנֵּי.", "לֹא", "יְגָ[רֵ]ר", "אָדָם", "אֶת", "הַמִּיטָּה", "וְאֶת", "הַכִּסֵּא", "וְאֶת", "הַסַּפְסָל", "וְאֶת", "הַקַּתֵידְרָה", "מִפְּנֵי", "שֶׁהוּא", "עוֹשֶׂה", "חֶרֶץ.", "וְרִבִּי", "שִׁמְעוֹן", "מַתִּיר.", "אָמַר", "רִבִּי", "חִינְנָא.", "כְּהָדָא", "דְתַנֵּי.", "דֶּלֶת", "גּוֹרֶרֶת", "מַחֲצֶלֶת", "גּוֹרֶרֶת", "קִינְקִילֹון", "גּוֹרֵר", "פּוֹתֵחַ", "וְנוֹעֵל", "בַּשַּׁבָּת.", "וְאֵין", "צָרִיךְ", "לוֹמַר", "בְּיוֹם", "טוֹב.", "וְתַנֵּי", "כֵן.", "מַחֲצֶלֶת", "שֶׁהִיא", "קְשׁוּרָה", "וּתְלוּיָה", "בֶעָמוּד", "פּוֹתֵחַ", "וְנוֹעֵל", "בַּשַּׁבָּת.", "וְאֵין", "צָרִיךְ", "לוֹמַר", "בְּיוֹם", "טוֹב."]

def participant (p : Person) : Bool :=
  if p = «hinena-horse-chain» then decide ((attribution6.drop 41).take 2 = ["רִבִּי", "חִינְנָא."]) else
  false

theorem twoIndependentGates (decorative : Prop) (leads : Prop) (groove : Prop) (usable : Prop) : (participant «hinena-horse-chain» = true) ∧
    (analogy «shimon-bar-yochai» decorative leads usable → (¬strict decorative leads groove usable ↔ functionTest decorative leads ∧ groove)) := by
  refine ⟨by decide, ?_⟩
  unfold functionTest strict analogy at *
  grind

theorem noUseArgumentFromDraggingAlone (decorative : Prop) (leads : Prop) (groove : Prop) (usable : Prop) : (participant «hinena-horse-chain» = true) ∧
    (decorative → ¬leads → analogy «shimon-bar-yochai» decorative leads usable → ¬usable ∧ strict decorative leads groove usable) := by
  refine ⟨by decide, ?_⟩
  unfold strict analogy at *
  grind

end Talmud.HorseChainPurpose
