import VerifiedTalmud.Catalog
/-! 9:1:7–8. The number counts marked stones; the flag marks a place between them. Over a single stone one is impure; with two, only between them. The flags mark flesh and a fixed grave. Flesh may decay, so it is not marked; Rebbi Mana told Rebbi Justus bar Shunem that a temporary loss of pure food is better than a permanent one. -/
namespace Talmud.MarkedStonesAndMarkedFlesh
open Catalog

def paragraph7 : List String := ["מָצָא", "אֶבֶן", "מְצוּיֶינֶת.", "אַף", "עַל", "פִּי", "שֶׁאֵין", "מְקַיְימִין", "כֵּן.", "הַמַּאֲהִיל", "עָלֶיהָ", "טָמֵא.", "אֲנִי", "אוֹמֵר", "מֵת", "קַמְצוֹץ", "הָיָה", "נָתוּן", "תַּחְתֶּיהָ.", "הָיוּ", "שְּׁתַּיִם.", "הַמַּאֲהִיל", "עֲלֵיהֶן", "טָהוֹר.", "בֵּינֵיהֶן", "טָמֵא.", "הָיָה", "חָרוּשׁ", "בֵּנְתַיִים.", "הֲרֵי", "הֵן", "כִּיחִידִיּוֹת.", "בֵּינֵיהֶן", "טָהוֹר.", "סְבִיבוֹתֵיהֶן", "טָמֵא."]
def paragraph8 : List String := ["תַּנֵּי.", "אֵין", "מְצַיְינִין", "עַל", "הַבָּשָׂר", "שֶׁמָּא", "נִתְאַכֵּל", "הַבָּשָׂר.", "רִבִּי", "יוּסְטֵא", "בַּר", "שׁוּנֵם", "בְּעָא", "קוֹמֵי", "רִבִּי", "מָנָא.", "לֹא", "נִמְצָא", "מְטַמֵּא", "טַהֲרוֹת", "לְמַפְרֵעַ.", "אָמַר", "לֵיהּ.", "מוּטָּב", "שֶּׁיִּתְקַלְקְלוּ", "בוֹ", "לְשָּׁעָה", "וְלֹא", "יִתְקַלְקְלוּ", "בוֹ", "לְעוֹלָם."]

def words : List String := paragraph7 ++ paragraph8
abbrev impureOver (stones : Nat) (between : Bool) : Bool := if stones = 1 then true else between
abbrev mark (onFlesh fixedGrave : Bool) : Bool := !onFlesh && fixedGrave

def inPassage (p : Person) : Bool :=
  if p = «rebbi-justus-b-shunem» then decide ((words.drop 44).take 4 = ["רִבִּי", "יוּסְטֵא", "בַּר", "שׁוּנֵם"]) else
  if p = «rabbi-mana-(ii)» then decide ((words.drop 50).take 2 = ["רִבִּי", "מָנָא."]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rebbi-justus-b-shunem» = true ∧
     inPassage «rabbi-mana-(ii)» = true ∧
     (words.drop 19).take 7 = ["הָיוּ", "שְּׁתַּיִם.", "הַמַּאֲהִיל", "עֲלֵיהֶן", "טָהוֹר.", "בֵּינֵיהֶן", "טָמֵא."]) ∧
    (impureOver 1 b = true ∧ impureOver 2 b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (g : Bool) :
    (inPassage «rebbi-justus-b-shunem» = true ∧
     inPassage «rabbi-mana-(ii)» = true ∧
     (words.drop 37).take 7 = ["אֵין", "מְצַיְינִין", "עַל", "הַבָּשָׂר", "שֶׁמָּא", "נִתְאַכֵּל", "הַבָּשָׂר."]) ∧
    (mark true g = false ∧ mark false g = g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.MarkedStonesAndMarkedFlesh
