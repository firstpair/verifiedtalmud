import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.WarningAndPayment
open Catalog

/- SOURCE: Jerusalem Talmud Terumot 7:1:7.
MODELING: Compare the intentional case on Yohanan's alternative sanctions with the combined disposition attributed to Meir. Only model the two dispositions, leaving procedure out. -/

def choice (p : Person) (warning : Prop) (pays : Prop) (otherPenalty : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (warning → otherPenalty ∧ ¬pays) ∧ (¬warning → pays ∧ ¬otherPenalty)

def combined (p : Person) (pays : Prop) (otherPenalty : Prop) := p=«rabbi-meir» ∧ pays ∧ otherPenalty

def attribution7 : List String := ["מַתְנִיתִין", "פְלִיגָא", "עַל", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ.", "וְהָא", "תַנִּינָן", "הָאוֹכֵל", "תְּרוּמָה", "שׁוֹגֵג.", "פָּתַר", "לָהּ", "כְּרִבִּי", "מֵאִיר", "דְּרִבִּי", "מֵאִיר", "אָמַר", "לוֹקֶה", "וּמְשַׁלֵּם.", "וְהָא", "תַנִּינָן", "הָאוֹכֵל", "תְּרוּמָה", "מֵזִיד.", "עַל", "דַּעְתֵּיהּ", "דְּנָתָן", "בַּר", "הוֹשַׁעְיָה", "דוּ", "אָמַר", "מְשַׁלֵּם", "וְאֵינוֹ", "לוֹקֶה", "נִיחָא.", "עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "יוֹחָנָן", "דּוּ", "אָמַר", "אִם", "הִתְרוּ", "בוֹ", "לוֹקֶה", "וְאִם", "לֹא", "הִתְרוּ", "בוֹ", "מְשַׁלֵּם.", "פָּתַר", "לָהּ", "מֵזִיד", "בְּלֹא", "הַתְרָיָיה.", "עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "לא", "שַׁנְיָיא", "הִיא", "מֵזִיד", "הִיא", "שׁוֹגֵג.", "הִיא", "הִתְרוּ", "בוֹ", "הִיא", "לֹא", "הִתְרוּ", "בוֹ.", "סָבַר", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "כְּרִבִּי", "מֵאִיר", "דּוּ", "אָמַר", "רִבִּי", "מֵאִיר", "לוֹקֶה", "וּמְשַׁלֵּם."]

def participant (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((attribution7.drop 2).take 5 = ["עַל", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ."]) else
  if p = «rebbi-nathan-b-hoshaiah» then decide ((attribution7.drop 28).take 3 = ["דְּנָתָן", "בַּר", "הוֹשַׁעְיָה"]) else
  false

theorem noCommonDisposition (warning : Prop) (pays : Prop) (otherPenalty : Prop) : (participant «rabbi-shimon-b-lakish» = true ∧
     participant «rebbi-nathan-b-hoshaiah» = true) ∧
    (choice «rabbi-yochanan-b-napacha» warning pays otherPenalty → ¬combined «rabbi-meir» pays otherPenalty) := by
  refine ⟨by decide, ?_⟩
  unfold choice combined at *
  grind

theorem whenPaymentIdentifiesACase (warning : Prop) (pays : Prop) (otherPenalty : Prop) : (participant «rabbi-shimon-b-lakish» = true ∧
     participant «rebbi-nathan-b-hoshaiah» = true) ∧
    (choice «rabbi-yochanan-b-napacha» warning pays otherPenalty → (pays ↔ ¬warning ∧ ¬otherPenalty)) := by
  refine ⟨by decide, ?_⟩
  unfold choice at *
  grind

end Talmud.WarningAndPayment
