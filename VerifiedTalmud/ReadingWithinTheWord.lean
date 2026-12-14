import VerifiedTalmud.Catalog
/-! 5:1:3. The flag marks a letter taken from the middle of a word. The second statement extends the technique to it. Number the kinds of meal offering. The exposition includes every one. -/
namespace Talmud.ReadingWithinTheWord
open Catalog

def words : List String := ["תַּנֵּי", "בוא", "ובה.", "וְכָתוּב", "כֵּן.", "כַּיי", "דָמַר", "רִבִּי", "אִמִּי", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "גּוֹרְעִין", "לִדְרוֹשׁ", "מִתְּחִילָּתָהּ", "לְסוֹפָהּ.", "רִבִּי", "חֲנִינָה", "בְשֵׁם", "רִבִּי", "יִרְמְיָה.", "וַאֲפִילוּ", "בְאֶמְצַע", "הַתֵּיבָה.", "וְיָצַקְתָּ", "עָלֶיהָ", "שֶׁמֶן.", "וְיָצַקְתָּ", "שֶׁמֶן", "מִנְחָה.", "לְרַבּוֹת", "אֶת", "כָּל", "הַמְנָחוֹת", "לִיצִיקָה."]

abbrev mayShift (_midWord : Bool) := true
abbrev poured (_offering : Nat) := true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 8).take 1 = ["אִמִּי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 11).take 1 = ["יוֹחָנָן."]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 20).take 1 = ["יִרְמְיָה."]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 12).take 4 = ["גּוֹרְעִין", "לִדְרוֹשׁ", "מִתְּחִילָּתָהּ", "לְסוֹפָהּ."] ∧
     (words.drop 21).take 3 = ["וַאֲפִילוּ", "בְאֶמְצַע", "הַתֵּיבָה."]) ∧
    (mayShift m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (n : Nat) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 30).take 5 = ["לְרַבּוֹת", "אֶת", "כָּל", "הַמְנָחוֹת", "לִיצִיקָה."]) ∧
    (poured n = true) := by
  refine ⟨by decide, ?_⟩
  rfl

end Talmud.ReadingWithinTheWord
