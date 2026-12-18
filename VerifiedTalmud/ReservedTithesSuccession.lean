import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ReservedTithesSuccession
open Catalog

/- SOURCE: Jerusalem Talmud Demai 6:2:10.
MODELING: Compare extending a tithe reservation to all named heirs with limiting it to Torah heirs, the unresolved question. Sons here means expressly reserved for sons, testing a claimant who is a son in that case. -/

def broad (sons : Prop) (heirs : Prop) := sons ∨ heirs

def narrow (sons : Prop) (heirs : Prop) (biblical : Prop) := sons ∨ (heirs ∧ biblical)

def attribution10 : List String := ["כֹּהֵן", "שֶׁמָּכַר", "שָׂדֶה", "לְיִשְׂרָאֵל", "וְאָמַר", "לוֹ", "עַל", "מְנָת", "שֶׁיִּהְיוּ", "הַמַּעְשְׂרוֹת", "שֶׁלִּי", "הַמַּעְשְׂרוֹת", "שֶׁלּוֹ.", "מֵת", "אֵין", "לְבָנָיו", "בְּמַעְשְׂרוֹת.", "לִי", "וּלְבָנַי", "וְלִי", "וּלְיוֹרְשַׁי", "יֵשׁ", "לוֹ", "בְמַעְשְׂרוֹת", "וּלְבָנָיו", "בְּמַעְשְׂרוֹת", "וּלְיוֹרְשָׁיו", "בְּמַעְשְׂרוֹת.", "רִבִּי", "יוּדָן", "בָּר", "שָׁלוֹם", "בְּעָא", "קוֹמֵי", "דְּרִבִּי", "יוֹסֵי", "עַד", "כְּדוֹן", "בְּיוֹרְשִׁין", "שֶׁהֵן", "מִדְּבַר", "תּוֹרָה", "אֲפִילוּ", "בְיוֹרְשִׁין", "שֶׁאֶינָן", "מִדְּבַר", "תּוֹרָה."]

def participant (p : Person) : Bool :=
  if p = «yudan-bar-shalom» then decide ((attribution10.drop 28).take 4 = ["רִבִּי", "יוּדָן", "בָּר", "שָׁלוֹם"]) else
  if p = «rabbi-yose-b-zevida» then decide ((attribution10.drop 34).take 2 = ["דְּרִבִּי", "יוֹסֵי"]) else
  false

theorem openCase (sons : Prop) (heirs : Prop) (biblical : Prop) : (participant «yudan-bar-shalom» = true ∧
     participant «rabbi-yose-b-zevida» = true) ∧
    (¬(broad sons heirs ↔ narrow sons heirs biblical) ↔ heirs ∧ ¬biblical ∧ ¬sons) := by
  refine ⟨by decide, ?_⟩
  unfold broad narrow at *
  grind

theorem personalReservation (sons : Prop) (heirs : Prop) (biblical : Prop) : (participant «yudan-bar-shalom» = true ∧
     participant «rabbi-yose-b-zevida» = true) ∧
    (broad sons heirs ∧ narrow sons heirs biblical → ¬sons → heirs ∧ biblical) := by
  refine ⟨by decide, ?_⟩
  unfold broad narrow at *
  grind

end Talmud.ReservedTithesSuccession
