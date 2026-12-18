import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ReturningRemnants
open Catalog

/- SOURCE: Jerusalem Talmud Terumot 11:4:12.
MODELING: Read the egg measure subject to the subsequent distinctions for purity and definite tithe, counting positive amounts only. -/

def returnDue (amount : Nat) (threshold : Nat) (pure : Prop) (definite : Prop) := 0<amount ∧ (definite ∨ pure ∨ threshold≤amount)

def attribution12 : List String := ["רִבִּי", "יוּדָן", "בַּר", "אַחְתֵּיהּ", "דְּרִבִּי", "יוֹסֵי", "בַּר", "חֲנִינָה", "בְשֵׁם", "רִבִּי", "יוֹסֵי", "בַּר", "חֲנִינָה", "פָּחוֹת", "מִיכֵּן", "נוֹתְנוֹ", "בְנֵירוֹ.", "רִבִּי", "יַנַּאי", "בְשֵׁם", "רִבִּי", "יוּדָן", "בְּאוֹכֶל", "כְּדֵי", "לְבַשֵּׁל", "בֵּיצָה", "קַלָּה.", "הָדָא", "דְתֵימַר", "בְּטָמֵא.", "הַךְ", "כְּבֵיצָה", "בְּטָמֵא.", "אֲבָל", "טָהוֹר", "אֲפִילוּ", "כָּל", "שֶׁהוּא", "צָרִיךְ", "לְהַחֲזִיר.", "בִּדְמַאי.", "אֲבָל", "בְּוַדַּאי", "בֵּין", "טָמֵא", "בֵּין", "טָהוֹר", "בֵּין", "רוֹב", "בֵּין", "מוּעָט", "צָרִיךְ", "לְהַחֲזִיר."]

def participant (p : Person) : Bool :=
  if p = «yudan-nephew-of-yose-ben-hanina» then decide ((attribution12.drop 0).take 8 = ["רִבִּי", "יוּדָן", "בַּר", "אַחְתֵּיהּ", "דְּרִבִּי", "יוֹסֵי", "בַּר", "חֲנִינָה"]) else
  if p = «rabbi-yose-b-chanina» then decide ((attribution12.drop 8).take 5 = ["בְשֵׁם", "רִבִּי", "יוֹסֵי", "בַּר", "חֲנִינָה"]) else
  if p = «rabbi-yannai» then decide ((attribution12.drop 17).take 2 = ["רִבִּי", "יַנַּאי"]) else
  if p = «rabbi-yudan» then decide ((attribution12.drop 19).take 3 = ["בְשֵׁם", "רִבִּי", "יוּדָן"]) else
  false

theorem failureClass (amount : Nat) (threshold : Nat) (pure : Prop) (definite : Prop) : (participant «yudan-nephew-of-yose-ben-hanina» = true ∧
     participant «rabbi-yose-b-chanina» = true ∧
     participant «rabbi-yannai» = true ∧
     participant «rabbi-yudan» = true) ∧
    (0<amount → (¬returnDue amount threshold pure definite ↔ ¬definite ∧ ¬pure ∧ amount<threshold)) := by
  refine ⟨by decide, ?_⟩
  unfold returnDue at *
  grind

theorem crossingByOne (amount : Nat) (threshold : Nat) (pure : Prop) (definite : Prop) : (participant «yudan-nephew-of-yose-ben-hanina» = true ∧
     participant «rabbi-yose-b-chanina» = true ∧
     participant «rabbi-yannai» = true ∧
     participant «rabbi-yudan» = true) ∧
    (0<amount → ¬returnDue amount threshold pure definite → (returnDue (amount+1) threshold pure definite ↔ amount+1=threshold)) := by
  refine ⟨by decide, ?_⟩
  unfold returnDue at *
  grind

end Talmud.ReturningRemnants
