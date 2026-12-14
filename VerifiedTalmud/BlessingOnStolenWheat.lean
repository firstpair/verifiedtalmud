import VerifiedTalmud.Catalog
/-! 1:1:22–24. The parable is taught in the name of Rabbi Eliezer ben Yaakov, who is not linked because two sages bear the name. Rabbi Meir applies the verse to the brothers of Joseph. Mode 0 is strict judgment, which has truth without peace; mode 1 is peace without judgment; mode 2 is compromise. -/
namespace Talmud.BlessingOnStolenWheat
open Catalog

def paragraph22 : List String := ["תַּנֵּי.", "רִבִּי", "לִיעֶזֶר", "בֶּן", "יַעֲקֹב", "אוֹמֵר.", "מַה", "תַלְמוּד", "לוֹמַר", "וּבֹצֵעַ", "בֵּרֵךְ", "נִאֵץ", "יי.", "מָשְׁלוּ", "מָשָׁל", "לְמָה", "הַדָּבָר", "דּוֹמֶה.", "לְאֶחָד", "שֶׁגָּנַב", "סְאָה", "חִיטִּין", "וְהוֹלִיכָהּ", "לַנַּחְתּוֹם", "וְהִפְרִישׁ", "חַלָּתָהּ", "וְהֶאֱכִילָהּ", "לְבָנָיו.", "הרֵי", "זֶה", "מְבָרֵךְ", "וְאֵינוֹ", "אלָּא", "מְנָאֵץ."]
def paragraph23 : List String := ["רִבִּי", "מֵאִיר", "אוֹמֵר.", "מַה", "תַלְמוּד", "לוֹמַר", "וּבֹצֵעַ", "בֵּרֵךְ", "נִאֵץ", "יי.", "אֵילּוּ", "אֲחֵי", "יוֹסֵף.", "שֶׁנֶּאֱמַר", "מַה", "בֶּצַע", "כִּי", "נַהֲרֹג", "אֶת", "אָחִינוּ", "וגו׳."]
def paragraph24 : List String := ["רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "קָרְחָה", "אוֹמֵר.", "מִצְוָה", "לְבַצֵּעַ.", "שֶׁנֶּאֱמַר", "אֱמֶת", "וּמִשְׁפַּט", "שָׁלוֹם.", "כָּל", "מָקוֹם", "שֶׁיֵּשׁ", "אֱמֶת", "אֵין", "מִשְׁפַּט", "שָׁלוֹם.", "יֵשׁ", "שָׁלוֹם", "אֵין", "מִשְׁפַּט", "אֱמֶת.", "וְאֵי", "זֶהוּ", "אֱמֶת", "שֶׁיֵּשׁ", "בּוֹ", "מִשְׁפַּט", "שָׁלוֹם.", "הֲוֵי", "אוֹמֵר.", "זֶה", "בִיצּוּעַ."]

def words : List String := paragraph22 ++ paragraph23 ++ paragraph24
abbrev blesses (stolen separatedHallah : Bool) := separatedHallah && !stolen
abbrev hasTruth (mode : Nat) : Bool := mode == 0 || mode == 2
abbrev hasPeace (mode : Nat) : Bool := mode == 1 || mode == 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 34).take 3 = ["רִבִּי", "מֵאִיר", "אוֹמֵר."]) else
  if p = «joseph» then decide ((words.drop 44).take 3 = ["אֵילּוּ", "אֲחֵי", "יוֹסֵף."]) else
  if p = «rabbi-yehoshua-b-korha» then decide ((words.drop 55).take 5 = ["רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "קָרְחָה", "אוֹמֵר."]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «joseph» = true ∧
     inPassage «rabbi-yehoshua-b-korha» = true ∧
     (words.drop 28).take 6 = ["הרֵי", "זֶה", "מְבָרֵךְ", "וְאֵינוֹ", "אלָּא", "מְנָאֵץ."]) ∧
    (blesses s true = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     inPassage «joseph» = true ∧
     inPassage «rabbi-yehoshua-b-korha» = true ∧
     (words.drop 87).take 2 = ["זֶה", "בִיצּוּעַ."]) ∧
    ((hasTruth 2 && hasPeace 2) = true ∧ (hasTruth 0 && hasPeace 0) = false ∧ (hasTruth 1 && hasPeace 1) = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BlessingOnStolenWheat
