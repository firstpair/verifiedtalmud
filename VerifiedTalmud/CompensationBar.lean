import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.CompensationBar
open Catalog

/- SOURCE: Jerusalem Talmud Terumot 7:1:14.
MODELING: Compare the financial consequence in the example involving loss of grain on a Festival. Include Meir's compatibility of payment with the lesser sanction in the comparison. Other grounds held fixed. -/

def compatible (p : Person) (excision : Prop) := p=«rabbi-meir» ∧ ¬excision

def stricter (excision : Prop) (otherPenalty : Prop) := ¬excision ∧ ¬otherPenalty

def attribution14 : List String := ["עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "מַה", "בֵּין", "אִילֵּין", "תַּנָּיֵי", "לְאִילֵּין", "רַבָּנִין", "לְלָאוִין", "לֹא", "לִכְרִיתוּת.", "אָמַר", "רִבִּי", "יוּדָן", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "דּוּ", "אָמַר", "כְּרִבִּי", "מֵאִיר", "דּוּ", "אָמַר", "לוֹקֶה", "וּמְשַׁלֵּם.", "אָמַר", "רִבִּי", "חֲנַנְיָה", "הַמֵּצִית", "גְּדִישׁוֹ", "שֶׁל", "חֲבֵירוֹ", "בְּיוֹם", "טוֹב", "בֵּינֵיהוֹן.", "אִילֵּין", "תַּנָּיֵי", "סָבְרִין", "מֵימַר", "הוֹאִיל", "וְאֵין", "בָּהֶן", "כָּרֵת", "מְשַׁלֵּם.", "וְאִילֵּין", "רַבָּנִין", "סָבְרִין", "מֵימַר", "הוֹאִיל", "וְיֵשׁ", "מַכּוֹת", "אֵינוֹ", "מְשַׁלֵּם.", "מֵעַתָּה", "אֵילּוּ", "נְעָרוֹת", "דְּלָא", "כְרַבָּנִין.", "אָמַר", "רִבִּי", "מַתַּנְיָה", "בְּבָא", "עַל", "הַמַּמְזֶרֶת", "בֵּינֵיהוֹן."]

def participant (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((attribution14.drop 2).take 4 = ["דְּרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ"]) else
  if p = «rabbi-yudan» then decide ((attribution14.drop 16).take 2 = ["רִבִּי", "יוּדָן"]) else
  if p = «rabbi-chanina-b-chama» then decide ((attribution14.drop 31).take 2 = ["רִבִּי", "חֲנַנְיָה"]) else
  if p = «rebbi-mattaniah» then decide ((attribution14.drop 64).take 2 = ["רִבִּי", "מַתַּנְיָה"]) else
  false

theorem discriminatingExample (excision : Prop) (otherPenalty : Prop) : (participant «rabbi-shimon-b-lakish» = true ∧
     participant «rabbi-yudan» = true ∧
     participant «rabbi-chanina-b-chama» = true ∧
     participant «rebbi-mattaniah» = true) ∧
    (compatible «rabbi-meir» excision ∧ ¬stricter excision otherPenalty ↔ otherPenalty ∧ ¬excision) := by
  refine ⟨by decide, ?_⟩
  unfold compatible stricter at *
  grind

theorem holdingPaymentFixed (excision : Prop) (otherPenalty : Prop) : (participant «rabbi-shimon-b-lakish» = true ∧
     participant «rabbi-yudan» = true ∧
     participant «rabbi-chanina-b-chama» = true ∧
     participant «rebbi-mattaniah» = true) ∧
    (¬stricter excision otherPenalty → (¬compatible «rabbi-meir» excision ↔ excision)) := by
  refine ⟨by decide, ?_⟩
  unfold compatible stricter at *
  grind

end Talmud.CompensationBar
