import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.FirstSevenDays
open Catalog
set_option autoImplicit false

def overlap (p : Person) (d : Nat) := p=«shmuel-(amora)» ∧ (1≤d ∧ d≤7 ∧ d≤30)

def attribution16 : List String := ["תַּמָּן", "תַּנִּינָן.", "קָטָן", "הַחוֹלֶה", "אֵין", "מוּלִין", "אוֹתוֹ", "עַד", "שֶׁיַּבְרִיא.", "שְׁמוּאֵל", "אָמַר.", "אֲפִילוּ", "אָחַזָתוֹ", "הַחַמָּה", "שָׁעָה", "אַחַת", "מַמְתִּינִין", "לוֹ", "עַד", "שְׁלֹשִׁים", "יוֹם.", "וְאוֹתָן", "שְׁלֹשִׁים", "יוֹם", "מַהוּ", "לְהַאֲכִילוֹ", "מֵחֲלָבָהּ", "שֶׁלַּתְּרוּמָה.", "מַהוּ", "לְסוֹכוֹ", "שֶׁמֶן", "שֶׁלַּתְּרוּמָה.", "נִישְׁמְעִינָהּ", "מִן", "הָדָא.", "הֶעָרֶל", "וְכָל", "הַטְּמֵאִים", "לֹא", "יֹאכְלוּ", "בַתְּרוּמָה", "וּנְשֵׁיהֶם", "וְעַבְדֵיהֶם", "יֹאכְלוּ.", "רִבִּי", "אָחָא", "בְשֵׁם", "רִבִּי", "תַנְחוּם", "בֵּירִבִּי", "חִיָיה.", "אֵין", "עָרְלָה", "אֶלָּא", "מִשְּׁמִינִי", "וְהָלְאָה.", "וְתַנֵּי", "כֵן.", "כָּל", "שְׁלֹשִׁים", "יוֹם", "אָסוּר", "לְהַאֲכִילֹה", "חֲלָבָהּ", "שֶׁלַּתְּרוּמָה", "וְאָסוּר", "לְסוֹכוֹ", "בַשֶּׁמֶן", "שֶׁלַּתְּרוּמָה.", "לֵילֵי", "שְׁמִינִי", "מַה", "אַתְּ", "עֲבַד", "לָהּ.", "מִן", "מַה", "דְתַנֵּי.", "לֵילֵי", "שְׁמִינִי", "הַנִּכְנַס", "לַדִּיר", "לְהִתְעַשֵּׂר.", "הָדָא", "אָמְרָה.", "לֵילֵי", "שְׁמִינִי", "כִשְׁמִינִי", "הוּא.", "וְתַנֵּי", "כֵן.", "כָּל", "שִׁבְעַת", "יָמִים", "מוּתָּר", "לְהַאֲכִילוֹ", "חֲלָבָהּ", "שֶׁלַּתְּרוּמָה", "וּמוּתָּר", "לְסוֹכוֹ", "בַשֶּׁמֶן", "שֶׁלַּתְּרוּמָה."]

def participant (p : Person) : Bool :=
  if p = «rav-aha» then decide ((attribution16.drop 44).take 2 = ["רִבִּי", "אָחָא"]) else
  if p = «rabbi-tanchum-b-chiya» then decide ((attribution16.drop 47).take 4 = ["רִבִּי", "תַנְחוּם", "בֵּירִבִּי", "חִיָיה."]) else
  false

theorem conflict (d : Nat) (x : 1≤d) (y : d≤30) : (participant «rav-aha» = true ∧
     participant «rabbi-tanchum-b-chiya» = true) ∧
    (¬overlap «shmuel-(amora)» d ↔ d≥8) := by
  refine ⟨by decide, ?_⟩
  unfold overlap at *
  grind

theorem boundary (d : Nat) (h : overlap «shmuel-(amora)» d) (k : ¬overlap «shmuel-(amora)» (d+1)) : (participant «rav-aha» = true ∧
     participant «rabbi-tanchum-b-chiya» = true) ∧
    (d=7 ∧ d+1≤30) := by
  refine ⟨by decide, ?_⟩
  unfold overlap at *
  grind

end Talmud.FirstSevenDays
