import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.InheritanceBridge
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 4:7:3.
MODELING: Samuel denies property acquisition through the declaration alone. Eleazar ben Arakh’s complete acquisition entails a contrary result only with a bridge to inheritance. -/

def estate (p : Person) (inherits : Prop) := p=«shmuel-(amora)» ∧ ¬inherits

def status (p : Person) (full : Prop) := p=«rabbi-elazar-b-arakh» ∧ full

def attribution3 : List String := ["רַב", "יְהוּדָה", "אָמַר", "בְּשֵׁם", "שְׁמוּאֵל.", "הָעוֹשֶׂה", "מַאֲמָר", "בִּיבִמְתּוֹ", "לֹא", "זָכָה", "בְנִיכְסֵי", "אָחִיו.", "וְאַף", "בֵּית", "שַׁמַּי", "מוֹדֵיי", "בָהּ.", "וְאַף", "רִבִּי", "שִׁמְעוֹן", "מוֹדֵיי", "בָהּ.", "וְלֹא", "כְרִבִּי", "לָעְזָר", "בֶּן", "עֲרָךְ.", "דְּרִבִּי", "לָעְזָר", "בֶּן", "עֲרָךְ", "אוֹמֵר.", "הַמַּאֲמָר", "קוֹנֶה", "קִינְיָין", "גָּמוּר", "בִּיבָמָה.", "הָיוּ", "שְׁתֵּי", "יְבָמוֹת.", "עָשָׂה", "מַאֲמָר", "בְּזוֹ", "וּבָעַל", "לְזוֹ.", "מַה", "נַפְשֵׁךְ.", "אִם", "בְּמַאֲמָר", "יִזְכֶּה", "אִם", "בְּבִיאָה", "יִזְכֶּה.", "אָמַר", "רִבִּי", "יוֹסֵה.", "מֵאַחַר", "שֶׁאֵינוֹ", "יָכוֹל", "לְקַיֵים", "אֶת", "אַחַת", "מֵהֶן", "לֹא", "זָכָה", "בְנִיכְסֵי", "אָחִיו."]

def participant (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution3.drop 0).take 2 = ["רַב", "יְהוּדָה"]) else
  if p = «shimon-bar-yochai» then decide ((attribution3.drop 18).take 2 = ["רִבִּי", "שִׁמְעוֹן"]) else
  if p = «rabbi-yose-b-zevida» then decide ((attribution3.drop 54).take 2 = ["רִבִּי", "יוֹסֵה."]) else
  false

theorem missingBridge (full : Prop) (inherits : Prop) : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «shimon-bar-yochai» = true ∧
     participant «rabbi-yose-b-zevida» = true) ∧
    (estate «shmuel-(amora)» inherits → status «rabbi-elazar-b-arakh» full → ¬(full → inherits)) := by
  refine ⟨by decide, ?_⟩
  unfold estate status at *
  grind

theorem bridgeConsequence (full : Prop) (inherits : Prop) : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «shimon-bar-yochai» = true ∧
     participant «rabbi-yose-b-zevida» = true) ∧
    ((full → inherits) → ¬(estate «shmuel-(amora)» inherits ∧ status «rabbi-elazar-b-arakh» full)) := by
  refine ⟨by decide, ?_⟩
  unfold estate status at *
  grind

end Talmud.InheritanceBridge
