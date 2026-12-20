import VerifiedTalmud.Catalog
/-! 6:3:1. For different metals, compare a weight of bullion with a claim understood to be in the general category of coin. Hold the other oath requirements fixed. Use the distinction considered by Yaakov bar Avinna to vary whether the demand accepts change. Assume different metals and measure the admitted amount and the demand in one monetary unit. No exchange rate is asserted. -/
namespace Talmud.MetalAndCurrencyInAPartialAdmission
open Catalog

def words : List String := ["משנה:", "לִטְרָא", "זָהָב", "לִי", "בְיָדֶךָ", "אֵין", "לְךָ", "בְיָדִי", "אֶלָּא", "לִטְרָא", "כֶסֶף", "פָּטוּר.", "דֵּינַר", "זָהָב", "לִי", "בְיָדֶךָ", "אֵין", "לְךָ", "בְיָדִי", "אֶלָּא", "דֵּינַר", "כֶּסֶף", "קטְרֵיסִית", "וּפוּנְדְּיוֹן", "וּפְרוּטָה", "חַיָיב", "שֶׁהַכֹּל", "מִין", "מַטְבֵּעַ", "אֶחָד."]
def context6s3p2 : List String := ["הלכה:", "לִיטְרָא", "זָהָב", "לִי", "בְיָדֶךָ", "כול׳.", "שְׁמוֹנֶה", "שֶׁלְּזָהָב", "יֵשׁ", "לִי", "בַכִּיס.", "וְנִמְצְאוּ", "שְׁמוֹנֶה", "דֵינָרֵי", "זָהָב.", "אוֹ", "חֲמִשִּׁים", "סֶלַע.", "וְנִמְצְאוּ", "מָאתַיִם", "דֵּינָר.", "אוֹ", "מָאתַיִם", "דֵּינָר.", "וְנִמְצְאוּ", "חֲמִשִּׁים", "סֶלַע.", "הֲרֵי", "אֵילּוּ", "חוּלִין.", "שְׁמוֹנֶה", "דֵינָרֵי", "זָהָב", "יֵשׁ", "לִי", "בַכִּיס.", "וְנִמְצְאוּ", "חֲמִשִּׁים", "סֶלַע.", "אוֹ", "מָאתַיִם", "דֵּינָר.", "וְנִמְצְאוּ", "חֲמִשִּׁים", "סֶלַע.", "הֲרֵי", "אֵילּוּ", "שֵׁינִי.", "לִיטְרָא", "זָהָב", "לִי", "בְיָדֶךָ", "אֵין", "לְךָ", "בְיָדִי", "אֶלָּא", "לִיטְרָא", "כֶסֶף", "פָּטוּר.", "דֵּינָר", "זָהָב", "יֵשׁ", "לִי", "בְיָדֶךָ.", "אֵין", "לְךָ", "בְיָדִי", "אֶלָּא", "דֵּינָר", "כֶסֶף.", "אָמַר", "רִבִּי", "יַעֲקֹב", "בַּר", "אַבִּינָּא.", "בְּקַדְמִיתָא", "הֲוֵינָן", "אָמְרִין.", "דֵּינָר", "זָהָב", "פְּרוטְרוּט.", "דֵּינָרֵי", "זָהָב", "אֵינָן", "פְּרוטְרוּט.", "אִילּוּ", "מַר.", "דֵּינָרֵי", "זָהָב", "זָהוּב.", "יֵאוּת.", "אַשְׁכַּח", "תַּנֵּי.", "דֵּינָר", "זָהוּב", "זָהָב", "פָּטוּר."]


def sameKind (coin general sameMetal : Bool) := sameMetal || (coin && general)
def partialAdmission (kind : Bool) (asked conceded : Nat) :=
  kind && decide (0 < conceded ∧ conceded < asked)

def inPassage (p : Person) : Bool :=
  if p = «rebbi-jacob-b-abinna» then decide ((context6s3p2.drop 70).take 5 = ["אָמַר", "רִבִּי", "יַעֲקֹב", "בַּר", "אַבִּינָּא."]) else
  false

theorem silverForGold (c g : Bool) :
    ((words.drop 1).take 11 = ["לִטְרָא", "זָהָב", "לִי", "בְיָדֶךָ", "אֵין", "לְךָ", "בְיָדִי", "אֶלָּא", "לִטְרָא", "כֶסֶף", "פָּטוּר."] ∧
     (words.drop 12).take 18 = ["דֵּינַר", "זָהָב", "לִי", "בְיָדֶךָ", "אֵין", "לְךָ", "בְיָדִי", "אֶלָּא", "דֵּינַר", "כֶּסֶף", "קטְרֵיסִית", "וּפוּנְדְּיוֹן", "וּפְרוּטָה", "חַיָיב", "שֶׁהַכֹּל", "מִין", "מַטְבֵּעַ", "אֶחָד."]) ∧
    ((sameKind c g false = true ↔ c = true ∧ g = true) ∧ sameKind false g false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases g <;> decide

theorem coinLanguage (a b : Nat) :
    (inPassage «rebbi-jacob-b-abinna» = true ∧
     (context6s3p2.drop 78).take 7 = ["דֵּינָר", "זָהָב", "פְּרוטְרוּט.", "דֵּינָרֵי", "זָהָב", "אֵינָן", "פְּרוטְרוּט."] ∧
     (words.drop 12).take 4 = ["דֵּינַר", "זָהָב", "לִי", "בְיָדֶךָ"] ∧
     (words.drop 25).take 5 = ["חַיָיב", "שֶׁהַכֹּל", "מִין", "מַטְבֵּעַ", "אֶחָד."]) ∧
    (partialAdmission (sameKind true true false) a b ≠ partialAdmission (sameKind true false false) a b ↔ 0 < b ∧ b < a) := by
  refine ⟨by decide, ?_⟩
  simp [partialAdmission, sameKind]

end Talmud.MetalAndCurrencyInAPartialAdmission
