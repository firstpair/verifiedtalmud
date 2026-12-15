import VerifiedTalmud.Catalog
/-! 3:3:1–3. Rabbi Yonah relates straightness to repentance. Hold the straight horn fixed and compare the separate coating rules with no lip contact or sound change. Distinguish the place touched by the mouth from surrounding gold. Heavy sound is attributed to the coating. -/
namespace Talmud.StraightShofarAndGilding
open Catalog

def paragraph1 : List String := ["משנה:", "שׁוֹפָר", "שֶׁל", "רֹאשׁ", "הַשָּׁנָה", "שֶׁל", "יָעֵל", "פָּשׁוּט", "וּפִיו", "מְצוּפֶּה", "זָהָב", "וּשְׁתֵּי", "חֲצוֹצְרוֹת", "מִן", "הַצְּדָדִין.", "שׁוֹפָר", "מַאֲרִיךְ", "וַחֲצוֹצְרוֹת", "מְקַצְּרוֹת", "שֶׁמִּצְוַת", "הַיּוֹם", "בַּשּׁוֹפָר:"]
def paragraph2 : List String := ["הלכה:", "אָמַר", "רִבִּי", "יוֹנָה.", "כְּדֵי", "שֶׁיִּפְשְׁטוּ", "לִבָּם", "בִּתְשׁוּבָה."]
def paragraph3 : List String := ["פִּיו", "מְצוּפֶּה", "זָהָב.", "צִּיפָּהוּ", "זָהָב", "מִבִּפְנִים", "פָּסוּל.", "מִבַּחוּץ", "כָּשֵׁר.", "צִּיפָּהוּ", "מְקוֹם", "הַנָּחַת", "פִּיו", "אוֹ", "שֶׁהָיָה", "קוֹלוֹ", "עָבֶה", "מַחְמַת", "הַצִּיפּוּי", "פָּסוּל."]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev coatingAllowed (inside contact heavy : Bool) := !(inside || contact || heavy)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yonah» then decide ((words.drop 24).take 2 = ["רִבִּי", "יוֹנָה."]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yonah» = true ∧
     (words.drop 5).take 3 = ["שֶׁל", "יָעֵל", "פָּשׁוּט"] ∧
     (words.drop 23).take 7 = ["אָמַר", "רִבִּי", "יוֹנָה.", "כְּדֵי", "שֶׁיִּפְשְׁטוּ", "לִבָּם", "בִּתְשׁוּבָה."] ∧
     (words.drop 33).take 6 = ["צִּיפָּהוּ", "זָהָב", "מִבִּפְנִים", "פָּסוּל.", "מִבַּחוּץ", "כָּשֵׁר."]) ∧
    (coatingAllowed true false false = false ∧ coatingAllowed false false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c h : Bool) :
    (inPassage «rabbi-yonah» = true ∧
     (words.drop 37).take 13 = ["מִבַּחוּץ", "כָּשֵׁר.", "צִּיפָּהוּ", "מְקוֹם", "הַנָּחַת", "פִּיו", "אוֹ", "שֶׁהָיָה", "קוֹלוֹ", "עָבֶה", "מַחְמַת", "הַצִּיפּוּי", "פָּסוּל."]) ∧
    (coatingAllowed false c h = false ↔ c = true ∨ h = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases h <;> decide

end Talmud.StraightShofarAndGilding
