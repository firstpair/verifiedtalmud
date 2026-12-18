import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.SpecificBequest
open Catalog

/- SOURCE: Jerusalem Talmud Maaser Sheni 5:3:6.
MODELING: In the inheritance analogy compare a specific bequest plus participation in the remainder to an exclusive bequest. Do not assign the two explanations individually to Huna or colleagues. -/

def inclusive (special : Nat) (share : Nat) (total : Nat) := total=special+share

def exclusive (special : Nat) (total : Nat) := total=special

def attribution6 : List String := ["רִבִּי", "בִּנְיָמִן", "בַּר", "גִּידוּל", "וְרִבִּי", "אָחָא", "הֲווֹן", "יְתִיבִין", "אָמְרִין", "וְהָא", "כְתִיב", "וְהָיָה", "הַכֹּהֵן", "בֶּן", "אַהֲרוֹן", "עִם", "הַלְוִיִּם", "בַּעְשֵׂר", "הַלְוִיִּם", "לִיתֵּן", "לוֹ", "תְרוּמַת", "מַעֲשֵׂר.", "וְהָכְתִיב", "וְהַלְוִיִּם", "יַעֲלוּ", "אֶת", "הַמַּעֲשֵׂר.", "רַב", "חוּנָא", "וַחֲבֵרַיָיא", "חַד", "מִינְהוֹן", "אָמַר", "לִבְנֵי", "לֵוִי", "מַה", "תַלְמוּד", "לוֹמַר", "וְלִבְנֵי", "אֶלָּא", "מִיכָּן", "שֶׁנּוֹתְנִין", "מַעֲשֵׂר", "לִכְהוּנָה.", "וְחָרָנָה", "אָמַר", "אֲפִילוּ", "לֵית", "כְּתִיב", "אֶלָּא", "לִבְנֵי", "נוֹתְנִין", "מַעֲשֵׂר", "לִכְהוּנָה.", "אִילּוּ", "מָאן", "דְּאָמַר", "פַּלָּן", "בְּרִי", "יְסַב", "מִקָּמַת", "פַּלָּן", "וּשְׁאָר", "נְכָסַיי", "יִירְשׁוּ", "בָנַיי", "דִּילְמָא", "לָא", "נְסַב", "עִמְּהוֹן."]

def participant (p : Person) : Bool :=
  if p = «rebbi-benjamin-b-gidul» then decide ((attribution6.drop 0).take 4 = ["רִבִּי", "בִּנְיָמִן", "בַּר", "גִּידוּל"]) else
  if p = «rav-aha» then decide ((attribution6.drop 4).take 2 = ["וְרִבִּי", "אָחָא"]) else
  if p = «aaron» then decide ((attribution6.drop 13).take 2 = ["בֶּן", "אַהֲרוֹן"]) else
  if p = «rav-huna» then decide ((attribution6.drop 28).take 2 = ["רַב", "חוּנָא"]) else
  false

theorem whatSeparatesTheReadings (special : Nat) (share : Nat) (total : Nat) : (participant «rebbi-benjamin-b-gidul» = true ∧
     participant «rav-aha» = true ∧
     participant «aaron» = true ∧
     participant «rav-huna» = true) ∧
    (inclusive special share total → (exclusive special total ↔ share=0)) := by
  refine ⟨by decide, ?_⟩
  unfold inclusive exclusive at *
  grind

theorem recoverableRemainder (special : Nat) (share : Nat) (total : Nat) : (participant «rebbi-benjamin-b-gidul» = true ∧
     participant «rav-aha» = true ∧
     participant «aaron» = true ∧
     participant «rav-huna» = true) ∧
    (inclusive special share total → total-special=share ∧ (special<total ↔ 0<share)) := by
  refine ⟨by decide, ?_⟩
  unfold inclusive at *
  grind

end Talmud.SpecificBequest
