import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.CoatRecovery
open Catalog

/- SOURCE: Jerusalem Talmud Terumot 7:2:6.
MODELING: Model access to the two respondents in the coat case. Do not add payments or resolve the pronoun in the later Levi example. -/

def elder (p : Person) (first : Prop) (second : Prop) := p=«rabbi-chiyya» ∧ first ∧ ¬second

def yannai (p : Person) (first : Prop) (second : Prop) := p=«rabbi-yannai» ∧ first ∧ second

def attribution6 : List String := ["הֵיךְ", "עֲבִידָה.", "רְאוּבֵן", "שֶׁגָּזַל", "מִשִּׁמְעוֹן", "וְהֶאֱכִילָהּ", "לְלֵוִי", "יָצָא", "יְדֵי", "גְזֵילוֹ.", "תַּפְלוּגְתָא", "דְרִבִּי", "חִיָיה", "רַבָּא", "וְרִבִּי", "יַנַּאי.", "דְּאִיתְפַּלְּגוּן", "גָּזַל", "מַעֲפָרָתוֹ", "שֶׁל", "זֶה", "וּנְתָנוֹ", "לְזֶה.", "רִבִּי", "לָעְזָר", "בְּשֵׁם", "רִבִּי", "חִיָיה", "רַבָּה", "מוֹצִיאִין", "מִן", "הָרִאשׁוֹן", "וְאֵין", "מוֹצִיאִין", "מִן", "הַשֵּׁנִי.", "רִבִּי", "יוֹחָנָן", "בְשֶׁם", "רִבִּי", "יַנַּאי", "אַף", "מוֹצִיאִין", "מִן", "השֵּׁנִי.", "וְאַף", "רִבִּי", "חִיָיה", "רוֹבָה", "מוֹדֵי", "מִכֵּיוָן", "שֶׁנְּתָנָהּ", "לְלֵוִי", "יָצָא", "בָהּ", "יְדֵי", "גְזֵילוֹ."]

def participant (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((attribution6.drop 23).take 2 = ["רִבִּי", "לָעְזָר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution6.drop 36).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  false

theorem sharedConclusion (first : Prop) (second : Prop) : (participant «rabbi-elazar-b-pedat» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    ((elder «rabbi-chiyya» first second ∨ yannai «rabbi-yannai» first second) ↔ first) := by
  refine ⟨by decide, ?_⟩
  unfold elder yannai at *
  grind

theorem decisiveFact (first : Prop) (second : Prop) : (participant «rabbi-elazar-b-pedat» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    (first → (yannai «rabbi-yannai» first second ∧ ¬elder «rabbi-chiyya» first second ↔ second)) := by
  refine ⟨by decide, ?_⟩
  unfold elder yannai at *
  grind

end Talmud.CoatRecovery
