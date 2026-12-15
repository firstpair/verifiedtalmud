import VerifiedTalmud.Catalog
/-! 1:1:15. If a standing wall of four handbreadths remains, a beam is needed, otherwise not. Rebbi Yose of the Caesarean tradition is taken as rabbi-yose-b-zevida, the project’s convention for the Jerusalem Talmud’s Amoraic Rebbi Yose; Rebbi Ḥiyya is left unnamed. People enter by one opening and leave by the breach, which they do not do with two openings. The difference holds only with a breach where people pass through that way. -/
namespace Talmud.BreachedAlleyNeedsABeam
open Catalog

def words : List String := ["מָבוֹי", "שֶׁנִּפְרָץ", "מִצִּידוֹ", "כְּלַפֵּי", "רֹאשׁוֹ.", "רַבָּנִן", "דְּקַיְסָרִין", "אָמְרִין", "רִבִּי", "חִיָיה", "רִבִּי", "יוֹסֵה.", "אִם", "יֵשׁ", "שָׁם", "עוֹמֵד", "אַרְבָּעָה", "צָרִיךְ", "קוֹרָה.", "וְאִי", "לֹא", "לֹא", "צָרִיךְ.", "מַה", "בֵינוֹ", "לְמָבוֹי", "שֶׁיֵּשׁ", "לוֹ", "שְׁנֵי", "פְתָחִים.", "אִילּוּ", "מָבוֹי", "שֶׁיֵּשׁ", "לוֹ", "שְׁנֵי", "פְתָחִים", "שֶׁמָּא", "אֵינוֹ", "נוֹתֵן", "קוֹרָה", "עַל", "אַחַת", "מֵהֶן", "וּמַתִּיר.", "אָמַר", "רַב", "נַחְמָן", "בַּר", "יַעֲקֹב.", "וּמָבוֹי", "שֶׁיֵּשׁ", "לוֹ", "שְׁנֵי", "פְתָחִים", "אֵין", "דֶּרֶךְ", "בְּנֵי", "אָדָם", "לִיכָּנֵס", "בְּפֶתַח", "הַזֶּה", "וְלָצֵאת", "בָּזֶה.", "בְּרַם", "הָכָא", "דֶּרֶךְ", "בְּנֵי", "אָדָם", "לִיכָּנֵס", "בְּפֶתַח", "זֶה", "וְלָצֵאת", "בַּפִּירְצָה."]

abbrev needsBeam (standing : Nat) : Bool := decide (4 ≤ standing)
abbrev differs (enterOneExitOther breach : Bool) : Bool := breach && enterOneExitOther
abbrev distinguisher : Person := «rav-nachman-b-yaakov»

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 45).take 4 = ["רַב", "נַחְמָן", "בַּר", "יַעֲקֹב."]) else
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 10).take 2 = ["רִבִּי", "יוֹסֵה."]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 12).take 6 = ["אִם", "יֵשׁ", "שָׁם", "עוֹמֵד", "אַרְבָּעָה", "צָרִיךְ"]) ∧
    (needsBeam n = true ↔ 4 ≤ n) := by
  refine ⟨by decide, ?_⟩
  simp [needsBeam]

theorem consequence  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 68).take 4 = ["לִיכָּנֵס", "בְּפֶתַח", "זֶה", "וְלָצֵאת"]) ∧
    (distinguisher = «rav-nachman-b-yaakov» ∧ differs true true = true ∧ differs true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BreachedAlleyNeedsABeam
