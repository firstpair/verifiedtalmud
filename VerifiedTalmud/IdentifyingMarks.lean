import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.IdentifyingMarks
open Catalog

/- SOURCE: Jerusalem Talmud Gittin 9:8:5.
MODELING: Restrict to the three reported signature marks of Abbahu, Hisda and Samuel. Count distinct represented signers, not instances of a signature. Assume reliable identification and one indicator per person. -/

def one (p : Person) (aleph : Nat) := p=«rabbi-abahu» ∧ aleph≤1

def two (p : Person) (samekh : Nat) := p=«rav-chisda» ∧ samekh≤1

def three (p : Person) (palm : Nat) := p=«shmuel-(amora)» ∧ palm≤1

def counted (aleph : Nat) (samekh : Nat) (palm : Nat) (total : Nat) := total=aleph+samekh+palm

def attribution5 : List String := ["אָמַר", "רִבִּי", "אֶלְעָזָר.", "דִּבְרֵי", "הַכֹּל", "הִיא.", "אָמַר", "רִבִּי", "יוֹחָנָן.", "דְּרִבִּי", "יְהוּדָה", "הִיא.", "אָמַר", "רִבִּי", "יוֹסֵי.", "לֹא", "בְעִית", "מִדַּעְתּוֹ", "דְּרִבִּי", "יוֹחָנָן", "פְּלִיג.", "בְּשִׁיטָּתוֹ", "הֵשִׁיבֵהוּ.", "לְאוֹרְכּוֹ.", "דּוּ", "אָמַר", "בְּשֵׁם", "רִבִּי", "זְעִירָא.", "מִכֵּיוָן", "שֶׁאֵינוֹ", "מָצוּי", "לְזַוֵוג", "וְלֹא", "זִיוֵוג.", "כֵּינִי", "מַתְנִיתָא.", "כָּתַב", "סוֹפֵר", "וָעֵד", "כָּשֵׁר.", "אִישׁ", "פְּלוֹנִי", "כָּשֵׁר.", "בֶּן", "אִישׁ", "פְּלוֹנִי", "כָּשֵׁר.", "אִישׁ", "פְּלוֹנִי", "בֶּן", "אִישׁ", "פְּלוֹנִי", "וְלֹא", "כָתַב", "עֵד", "כָּשֵׁר.", "כָּתַב", "חְנִיכָתוֹ", "וַחֲנִיכָתָהּ", "פָּסוּל.", "רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "אֲפִילוּ", "כָתַב", "אִינּוֹ.", "כָּשֵׁר.", "רִבִּי", "אַבָּהוּ", "כָתַב", "אל״ף.", "רַב", "חִסְדָּא", "כָתַב", "סמ״ך.", "שְׁמוּאֵל", "כָּתַב", "חָרוּתָא."]

def participant (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((attribution5.drop 0).take 3 = ["אָמַר", "רִבִּי", "אֶלְעָזָר."]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution5.drop 6).take 3 = ["אָמַר", "רִבִּי", "יוֹחָנָן."]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((attribution5.drop 9).take 3 = ["דְּרִבִּי", "יְהוּדָה", "הִיא."]) else
  if p = «rav-zera» then decide ((attribution5.drop 26).take 3 = ["בְּשֵׁם", "רִבִּי", "זְעִירָא."]) else
  false

theorem residualSigner (aleph : Nat) (samekh : Nat) (palm : Nat) (total : Nat) : (participant «rabbi-elazar-b-pedat» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-yehudah-b-ilai» = true ∧
     participant «rav-zera» = true) ∧
    (one «rabbi-abahu» aleph → two «rav-chisda» samekh → three «shmuel-(amora)» palm → counted aleph samekh palm total → total=2 → aleph=0 ∨ samekh=0 → palm=1) := by
  refine ⟨by decide, ?_⟩
  unfold one two three counted at *
  grind

theorem lettersAlone (aleph : Nat) (samekh : Nat) (palm : Nat) (total : Nat) : (participant «rabbi-elazar-b-pedat» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-yehudah-b-ilai» = true ∧
     participant «rav-zera» = true) ∧
    (one «rabbi-abahu» aleph → two «rav-chisda» samekh → three «shmuel-(amora)» palm → counted aleph samekh palm total → total=2 → (palm=0 ↔ aleph=1 ∧ samekh=1)) := by
  refine ⟨by decide, ?_⟩
  unfold one two three counted at *
  grind

end Talmud.IdentifyingMarks
