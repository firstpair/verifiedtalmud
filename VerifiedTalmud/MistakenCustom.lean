import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.MistakenCustom
open Catalog

/- SOURCE: Jerusalem Talmud Taanit 1:6:4.
MODELING: Abun’s distinction for an objectively permitted practice treated as forbidden. Restrict to mistaken belief versus knowingly adopted restraint. -/

def answer (p : Person) (knows : Prop) (asks : Prop) (released : Prop) := p=«rabbi-abun-jerusalem» ∧ (asks → (released ↔ ¬knows))

def attribution4 : List String := ["אָמַר", "רִבִּי", "חִינְנָא.", "כָּל", "הַדְּבָרִים", "מִנְהָג.", "אָעִין", "דְּשֵׁיטִּין", "הֲווּן", "בְּמִגדַּל", "צְבָעַיְיא.", "אָתוּן", "וּשְׁאָלוּן", "לְרִבִּי", "חֲנַנְיָה", "חֲבֵרֵהוֹן", "דְּרַבָּנִן.", "מָהוּ", "מֵיעֲבֲד", "בְּהוֹן", "עֲבִידָא.", "אָמַר", "לָהֶן.", "מִכֵּיוָן", "שֶׁנָּהֲגוּ", "אֲבוֹתֵיכֶם", "בָּהֶם", "בְּאִיסּוּר", "אַל", "תְּשַׁנּוּ", "מִנהַג", "אֲבוֹתֵיכֶם", "נוּחֵי", "נֶפֶשׁ.", "רִבִּי", "לָעְזָר", "בְּשֵׁם", "רִבִּי", "אָבוּן.", "כָּל", "דָּבָר", "שֶׁהוּא", "מוּתָּר", "וְהוּא", "טוֹעֶה", "בוֹ", "בְאִסּוּר", "נִשְׁאַל", "וּמַתִּירִין", "לוֹ.", "וְכָל", "דָּבָר", "שֶׁהוּא", "יוֹדֵעַ", "בוֹ", "שֶׁהוּא", "מוּתָּר", "וְהוּא", "נוֹהֵג", "בּוֹ", "בְאִיסּוּר", "נִשְׁאַל", "וְאֵין", "מַתִּירִין", "לוֹ."]

def participant (p : Person) : Bool :=
  if p = «hinena-customs» then decide ((attribution4.drop 1).take 2 = ["רִבִּי", "חִינְנָא."]) else
  if p = «rebbi-hananiah-the-colleague-of-the-rabbis» then decide ((attribution4.drop 13).take 4 = ["לְרִבִּי", "חֲנַנְיָה", "חֲבֵרֵהוֹן", "דְּרַבָּנִן."]) else
  if p = «rabbi-elazar-b-pedat» then decide ((attribution4.drop 34).take 2 = ["רִבִּי", "לָעְזָר"]) else
  false

theorem recoverMotive (knows : Prop) (asks : Prop) (released : Prop) : (participant «hinena-customs» = true ∧
     participant «rebbi-hananiah-the-colleague-of-the-rabbis» = true ∧
     participant «rabbi-elazar-b-pedat» = true) ∧
    (answer «rabbi-abun-jerusalem» knows asks released → asks → (¬released ↔ knows)) := by
  refine ⟨by decide, ?_⟩
  unfold answer at *
  grind

theorem consultationCondition (knows : Prop) (asks : Prop) : (participant «hinena-customs» = true ∧
     participant «rebbi-hananiah-the-colleague-of-the-rabbis» = true ∧
     participant «rabbi-elazar-b-pedat» = true) ∧
    (¬asks → answer «rabbi-abun-jerusalem» knows asks True ∧ answer «rabbi-abun-jerusalem» knows asks False) := by
  refine ⟨by decide, ?_⟩
  unfold answer at *
  grind

end Talmud.MistakenCustom
