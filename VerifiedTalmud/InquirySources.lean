import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.InquirySources
open Catalog
set_option autoImplicit false

def inquiries (a b : Nat) := (a=3 ∧ b=4)

def attribution3 : List String := ["מְנַיִין", "לְשֶׁבַע", "חֲקִירוֹת.", "תַּנָּא", "שְׁמוּאֵל", "הַזָּקֵן", "קוּמֵי", "רִבִּי", "אָחָא.", "וְדָרַשְׁתָּ", "וְחָקַרְתָּ", "וְשָׁאַלְתָּ", "הֵיטֵב", "וְהִנֵּה", "אֱמֶת", "נָכוֹן.", "אָמַר", "לֵיהּ.", "לָא", "תְהֵא", "קְרָא", "וַאֲזִיל", "אֶלָּא", "וְדָרַשְׁתָּ", "וְחָקַרְתָּ", "וְשָׁאַלְתָּ", "הֵיטֵב", "וְהוּגַּד", "לְךָ", "וְשָׁמָעְתָּ", "וְשָׁאַלְתָּ", "הֵיטֵב.", "הֵיטֵב", "הֵיטֵב", "לִגְזֵירָה", "שָׁוָה.", "לִיתֵּן", "[לְ]כָל", "אַחַת", "וְאַחַת", "שְׁמוּעָה", "שְׁאֵלָה", "דְּרִישָׁה", "וַחֲקִירָה.", "רִבִּי", "יִצְחָק", "מַקְשֵׁי", "לָהּ.", "הֲווֹן", "תְּפִיסִין", "בְּחַד", "לֵיסְטֵיס", "דְּטִיבֵּרִיָּא", "אָמְרִין.", "כְּדוֹן", "קְטוֹל", "כְּדוֹן", "קְטַל.", "וּמְנַיִין", "לָזֶה", "שֶׁבַע", "חֲקִירוֹת.", "אִיסִּי", "אָמַר.", "כָּל", "זְמַן", "שֶׁאִילּוּ", "הָעֵדִים", "יְכוֹלִין", "לְהִזְדַּמֵּם", "עַל", "אוֹתָהּ", "עֵדוּת", "אֵין", "הַהוֹרֵג", "נֶהֱרָג."]

def participant (p : Person) : Bool :=
  if p = «samuel-the-elder-sanhedrin» then decide ((attribution3.drop 4).take 2 = ["שְׁמוּאֵל", "הַזָּקֵן"]) else
  if p = «rav-aha» then decide ((attribution3.drop 7).take 2 = ["רִבִּי", "אָחָא."]) else
  if p = «rabbi-yitzhak» then decide ((attribution3.drop 44).take 2 = ["רִבִּי", "יִצְחָק"]) else
  if p = «issi-seven-inquiries» then decide ((attribution3.drop 62).take 2 = ["אִיסִּי", "אָמַר."]) else
  false

theorem combination (a b : Nat) (x : inquiries a b) : (participant «samuel-the-elder-sanhedrin» = true ∧
     participant «rav-aha» = true ∧
     participant «rabbi-yitzhak» = true ∧
     participant «issi-seven-inquiries» = true) ∧
    (a+b=7 ∧ a<7 ∧ b<7) := by
  refine ⟨by decide, ?_⟩
  unfold inquiries at *
  grind

theorem duplication (a b k : Nat) (x : inquiries a b) : (participant «samuel-the-elder-sanhedrin» = true ∧
     participant «rav-aha» = true ∧
     participant «rabbi-yitzhak» = true ∧
     participant «issi-seven-inquiries» = true) ∧
    ((a+b-k=7 ↔ k=0) ∧ a+b-1=6) := by
  refine ⟨by decide, ?_⟩
  unfold inquiries at *
  grind

end Talmud.InquirySources
