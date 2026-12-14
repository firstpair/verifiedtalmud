import VerifiedTalmud.Catalog
/-! 1:1:21. The first flag marks arranging a compromise, the second that the one arranging it sits as judge. He sins; the law must pierce the mountain, as Moses did. Aaron made peace, walking “in peace and uprightness”: one who is not judging may bring the parties together. -/
namespace Talmud.CompromiseAndPeacemaking
open Catalog

def words : List String := ["תַנֵּי.", "רִבִּי", "אֱלִיעֶזֶר", "בֶּן", "רִבִּי", "יוֹסֵי", "הַגָּלִילִי", "אוֹמֵר.", "הַמְבַצֵּעַ", "חוֹטֵא", "וְהַמְבָרֵךְ", "אֶת", "הַמְבַצֵּעַ", "הֲרֵי", "זֶה", "כִּמְנָאֵץ", "לִפְנֵי", "הַמָּקוֹם.", "שֶׁנֶּאֱמַר", "בּוֹצֵעַ", "בֵּרֵךְ", "נִאֵץ", "יי.", "אֶלָּא", "יִקּוֹב", "הַדִּין", "אֶת", "הָהָר", "כְּשֶׁעָשָׂה", "מֹשֶׁה.", "אֲבָל", "אַהֲרֹן", "מֵשִׂים", "שָׁלוֹם.", "שֶׁנֶּאֱמַר", "בְּשָׁלוֹם", "וּבְמִישׁוֹר", "הָלַךְ", "אִתִּי."]

abbrev approved (compromises judges : Bool) := !compromises || !judges

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-r-yose-hagelili» then decide ((words.drop 1).take 6 = ["רִבִּי", "אֱלִיעֶזֶר", "בֶּן", "רִבִּי", "יוֹסֵי", "הַגָּלִילִי"]) else
  if p = «moses» then decide ((words.drop 28).take 2 = ["כְּשֶׁעָשָׂה", "מֹשֶׁה."]) else
  if p = «aaron» then decide ((words.drop 31).take 1 = ["אַהֲרֹן"]) else
  false

theorem textualCase (j : Bool) :
    (inPassage «rabbi-eliezer-b-r-yose-hagelili» = true ∧
     inPassage «moses» = true ∧
     inPassage «aaron» = true ∧
     (words.drop 8).take 2 = ["הַמְבַצֵּעַ", "חוֹטֵא"]) ∧
    (approved true true = false ∧ approved false j = true) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

theorem consequence (c j : Bool) :
    (inPassage «rabbi-eliezer-b-r-yose-hagelili» = true ∧
     inPassage «moses» = true ∧
     inPassage «aaron» = true ∧
     (words.drop 30).take 3 = ["אֲבָל", "אַהֲרֹן", "מֵשִׂים"]) ∧
    (approved true false = true ∧ (approved c j = false ↔ (c = true ∧ j = true))) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases j <;> decide

end Talmud.CompromiseAndPeacemaking
