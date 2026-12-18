import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ColdAsh
open Catalog
set_option autoImplicit false

def storage (p : Person) (b s : Prop) := p=«rabbi-yannai» ∧ (b ∧ ¬s)

def attribution3 : List String := ["תַּנֵּי.", "אֵין", "טוֹמְנִין", "בְּרֶמֶץ.", "אָמַר", "רִבִּי", "זְעִירָא.", "הָדָא", "אָמְרָה.", "אֶפֶר", "שֶׁצָּנַן", "מוּתָּר", "לִטְמוֹן", "בּוֹ.", "כְּהָדָא", "בְרַתֵּיהּ", "דְּרִבִּי", "יַנַּאי", "הֲוָות", "מְשַׁמְּשָׁה", "קוֹמוֹי", "אָבוֹי", "וַהֲוָות", "מַעֲלָה", "קוֹמוֹי", "תַבְשִׁילִין", "רוֹתְחִין.", "אֲמַר", "לָהּ.", "הֵיךְ", "אִיתְעֲבִידָא.", "אָמְרָה", "לֵיהּ.", "בְּמָרָא", "וְגִיפְתָּא.", "אֲמַר", "לָהּ.", "לָא", "תְהִי", "עָבְדָה", "כֵן", "אֶלָּא", "בְמָרָה", "גַּו", "קוּפְתָה", "וִיהֲבָה", "קוּפְתָה", "עַל", "גִּיפְתָּא.", "אָמַר", "רִבִּי", "זְעִירָא.", "בְּהָדָא", "רִבִּי", "חֲנִינָה", "פְלִיג.", "דָּרַשׁ", "רִבִּי", "אָחָא", "בְשֵׁם", "רִבִּי", "חֲנִינָה.", "הַגֶּפֶת", "מִלְּמַטָּן", "וְתֶבֶן", "מִיכָּן", "וּמִיכָּן", "אָסוּר.", "וּמוֹדֵה", "בָהּ", "רִבִּי", "יַנַּאי."]

def participant (p : Person) : Bool :=
  if p = «rav-zera» then decide ((attribution3.drop 4).take 4 = ["אָמַר", "רִבִּי", "זְעִירָא.", "הָדָא"]) else
  if p = «rabbi-chanina-b-chama» then decide ((attribution3.drop 53).take 3 = ["רִבִּי", "חֲנִינָה", "פְלִיג."]) else
  if p = «rav-aha» then decide ((attribution3.drop 57).take 2 = ["רִבִּי", "אָחָא"]) else
  false

theorem contrast (b s : Prop) : (participant «rav-zera» = true ∧
     participant «rabbi-chanina-b-chama» = true ∧
     participant «rav-aha» = true) ∧
    ((storage «rabbi-yannai» b s ∧ ¬storage «rabbi-yannai» b True) ↔ b ∧ ¬s) := by
  refine ⟨by decide, ?_⟩
  unfold storage at *
  grind

theorem diagnosis (b s : Prop) (x : ¬storage «rabbi-yannai» b s) : (participant «rav-zera» = true ∧
     participant «rabbi-chanina-b-chama» = true ∧
     participant «rav-aha» = true) ∧
    ((b → s) ∧ (¬s → ¬b) ∧ ¬storage «rabbi-yannai» False s) := by
  refine ⟨by decide, ?_⟩
  unfold storage at *
  grind

end Talmud.ColdAsh
