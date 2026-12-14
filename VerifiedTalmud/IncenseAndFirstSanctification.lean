import VerifiedTalmud.Catalog
/-! 4:5:7–8. Three maneh are set aside on the eve of the day. A true flag marks Rabbi Yose, who includes it. -/
namespace Talmud.IncenseAndFirstSanctification
open Catalog

def paragraph7 : List String := ["דַּקָּה.", "מַה", "תַלְמוּד", "לוֹמַר.", "לְפִי", "שֶׁנֶּאֱמַר", "וְשָׁחַקְתָּ", "מִמֶּנָּה", "הָדֵק.", "אִם", "כֵּן", "לָמָּה", "נֶּאֱמַר", "דַּקָּה.", "שֶׁתְּהֵא", "דַקָּה", "מִן", "הַדַּקָּה.", "כֵּיצַד", "הוּא", "עוֹשֶׂה.", "מַפְרִישׂ", "שְׁלֹשֶׁת", "מָנִים", "מֵעֶרֶב", "יוֹם", "הַכִּיפּוּרִים", "וּמַחֲזִירָן", "לַמַּכְתֶּשֶׁת", "כְּדֵי", "לְמַלָּאוֹת", "מִמֶּנָּה", "חָפְנָיו", "כְּדֵי", "לְקַיֵים", "בָּהּ", "דַּקָּה", "מִן", "הַדַּקָּה."]
def paragraph8 : List String := ["אָמַר", "רִבִּי", "יוֹנָה.", "חוּץ", "מִקִּידּוּשׁ", "הָרִאשׁוֹן.", "אָמַר", "רִבִּי", "יוֹסֵה.", "וַאֲפִילוּ", "מִקִּידּוּשׁ", "הָרִאשׁוֹן.", "מַתְנִיתָה", "פְלִיגָא", "עַל", "רִבִּי", "יוֹנָה.", "כָּל", "הַכֵּלִים", "שֶׁהָיוּ", "בַמִּקְדָּשׁ", "הָיוּ", "רְאוּיִין", "לְקִידּוּשׁ", "יָדַיִם", "וְרַגְלַיִם.", "פָּתַר", "לָהּ.", "חוּץ", "מִקִּידּוּשׁ", "הָרִאשׁוֹן.", "מַתְנִיתָה", "פְלִיגָא", "עַל", "רִבִּי", "יוֹסֵה.", "הַכִּיוֹר", "וְהַכָּן", "מְעַכְּבִין.", "פָּתַר", "לָהּ.", "מְקוֹמַן", "מְעַכֵּב."]

def words : List String := paragraph7 ++ paragraph8
abbrev included (yose : Bool) := yose

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yonah» then decide ((words.drop 41).take 1 = ["יוֹנָה."]) else
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 47).take 1 = ["יוֹסֵה."]) else
  false

theorem textualCase (m : Nat) :
    (inPassage «rabbi-yonah» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 21).take 6 = ["מַפְרִישׂ", "שְׁלֹשֶׁת", "מָנִים", "מֵעֶרֶב", "יוֹם", "הַכִּיפּוּרִים"]) ∧
    (m = 3 → m - 2 = 1) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yonah» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 42).take 3 = ["חוּץ", "מִקִּידּוּשׁ", "הָרִאשׁוֹן."] ∧
     (words.drop 48).take 3 = ["וַאֲפִילוּ", "מִקִּידּוּשׁ", "הָרִאשׁוֹן."]) ∧
    (included a ≠ included b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.IncenseAndFirstSanctification
