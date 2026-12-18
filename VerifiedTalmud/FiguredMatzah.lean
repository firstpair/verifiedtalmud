import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.FiguredMatzah
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 2:4:11.
MODELING: Test the stated distinction between making a patterned cake and fulfilling the obligation with it. All other requirements are independent. -/

def permission (patterned : Prop) := ¬patterned

def fulfillment (otherwiseFit : Prop) := otherwiseFit

def attribution11 : List String := ["יוֹצְאִין", "בְּמַצָּה", "עָבָה", "עַד", "טֶפַח", "כְּלֶחֶם", "הַפָּנִים.", "יוֹצְאִין", "בְּמַצָּה", "נָא", "כְּדִי", "שֶׁתִּיפָּרֵס", "וְלֹא", "תֵיעָשֶׂה", "גִידִין", "גִּידִין.", "מַצָּה", "הַיְּשָׁנָה", "תַפְלוּגְתָא", "דְבֵית", "שַׁמַּי", "וּבֵית", "הִלֵּל.", "אָמַר", "רִבִּי", "יוֹסֵה.", "דִּבֵרְי", "הַכֹּל", "הִיא.", "מִכֵּיוָן", "שֶׁלֹּא", "עֲשָׂאָהּ", "לְשֵׁם", "הַפֶּסַח", "דָּבָר", "בָּרִיא", "שֶׁלֹּא", "דֵיקְדֵּק", "בָּהּ.", "יוֹצְאִין", "בִּסְרוּקִין", "בֵּין", "מְצוּיָירִין", "בֵּין", "שֶׁאֵינָן", "מְצוּיָירִין.", "אַף", "עַל", "פִּי", "שֶׁאָמְרוּ.", "אֵין", "עוֹשִׂין", "סְרִיקִין", "מְצוּיָירִין", "בַּפֶּסַח."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yose-b-zevida» then decide ((attribution11.drop 24).take 2 = ["רִבִּי", "יוֹסֵה."]) else
  false

theorem priorRestriction (patterned : Prop) (otherwiseFit : Prop) : (participant «rabbi-yose-b-zevida» = true) ∧
    (fulfillment otherwiseFit ∧ ¬permission patterned ↔ patterned ∧ otherwiseFit) := by
  refine ⟨by decide, ?_⟩
  unfold permission fulfillment at *
  grind

theorem neitherDirectionFollows  : (participant «rabbi-yose-b-zevida» = true) ∧
    (permission False ∧ ¬fulfillment False ∧ fulfillment True ∧ ¬permission True) := by
  refine ⟨by decide, ?_⟩
  unfold permission fulfillment at *
  grind

end Talmud.FiguredMatzah
