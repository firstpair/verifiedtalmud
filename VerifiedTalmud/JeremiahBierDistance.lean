import VerifiedTalmud.Catalog
/-! 7:1:16. Encode only the two positions reported in the response to the apparent counterexample to Rabbi Yose bar Hanina. With position as the sole varying premise, a reply followed by silence fixes the order of positions. -/
namespace Talmud.JeremiahBierDistance
open Catalog

def words : List String := ["רִבִּי", "יוֹנָה", "רִבִּי", "יוֹסֵי", "גְלִילִיָּא", "בְשֵׁם", "רִבִּי", "יוֹסֵי", "בֶּן", "חֲנִינָה.", "אֵין", "שׁוֹאֲלִין", "הֲלָכוֹת", "לִפְנֵי", "מִיטָּתוֹ", "שֶׁלְּמֵת.", "וְהָא", "רִבִּי", "יוֹחָנָן", "שָׁאַל", "לְרִבִּי", "יַנַּיי", "קוֹמֵי", "עַרְסֵיהּ", "דְּרִבִּי", "שִׁמְעוֹן", "בֶּן", "יוֹצָדָק.", "הִקְדִּישׁ", "עוֹלָתוֹ", "לְבֶדֶק", "הַבַּיִת.", "וְהוּא", "מְגִיב", "לֵיהּ.", "אָמַר.", "כַּד", "הֲוָה", "מַסְקִין", "לֵיהּ", "לְסִידְרָא.", "וְהָא", "רִבִּי", "יִרְמְיָה", "שָׁאַל", "לְרִבִּי", "זְעִירָא", "קוֹמֵי", "עַרְסֵיהּ", "דְּרִבִּי", "שּׁמְעוֹן", "וּדְרִבִּי", "שְׁמוּאֵל", "בַּר", "רַב", "יִצְחָק", "והוּא", "מְגִיב", "לֵיהּ.", "אָמַר.", "כַּד", "הֲוָה", "רָחִיק", "הֲוָה", "מְגִיב", "לֵיהּ.", "כַּד", "הֲוָה", "קָרִיב", "לָא", "הֲוָה", "מְגִיב", "לֵיהּ."]

abbrev reply (nearBier : Bool) := !nearBier

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 43).take 1 = ["יִרְמְיָה"]) else
  if p = «rav-zera» then decide ((words.drop 46).take 1 = ["זְעִירָא"]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 9).take 1 = ["חֲנִינָה."]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 42).take 5 = ["רִבִּי", "יִרְמְיָה", "שָׁאַל", "לְרִבִּי", "זְעִירָא"] ∧
     (words.drop 60).take 6 = ["כַּד", "הֲוָה", "רָחִיק", "הֲוָה", "מְגִיב", "לֵיהּ."]) ∧
    (reply n = true ↔ n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 66).take 7 = ["כַּד", "הֲוָה", "קָרִיב", "לָא", "הֲוָה", "מְגִיב", "לֵיהּ."]) ∧
    (reply a = true ∧ reply b = false ↔ a = false ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.JeremiahBierDistance
