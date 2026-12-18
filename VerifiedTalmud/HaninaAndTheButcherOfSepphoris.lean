import VerifiedTalmud.Catalog
/-! 8:3:10. In the story, the cited verse assigns torn meat to the dogs, while the butcher fed it to customers. Use the index’s standard Ḥanina identification for the unqualified name in Sepphoris. Model the narrative’s explanation of the reply, without deriving a general rule about treatment of the dead. -/
namespace Talmud.HaninaAndTheButcherOfSepphoris
open Catalog

def words : List String := ["מַעֲשֶׂה", "בְּטַבָּח", "בְּצִיפּוֹרִי", "שֶׁהָיָה", "מַאֲכִיל", "יִשְׂרָאֵל", "נְבֵילוֹת", "וּטְרֵיפוֹת.", "פַּעַם", "אַחַת", "שָׁתָה", "יַיִן", "בְּעֶרֶב", "שַׁבָּת", "וְעָלָה", "לְגַג", "וְנָפַל", "וּמֵת.", "וְהָיוּ", "כְּלָבִים", "מְלַקְקִין", "בְדָמוֹ.", "אָתוּן", "וְשָׁאֲלוּן", "לְרִבִּי", "חֲנִינָה", "מַהוּ", "מִירְמִיתֵיהּ", "מִן", "קוֹמֵיהוֹן.", "אָמַר", "לוֹן", "כְּתִיב", "וּבָשָׂר", "בַּשָּׂדֶה", "טְרֵיפָה", "לֹא", "תֹאכֵלוּ", "לַכֶּלֶב", "תַּשְׁלִיכוּן", "אוֹתוֹ.", "וְזֶה", "הָיָה", "גוֹזֵל", "אֶת", "הַכְּלָבִים", "וּמַאֲכִיל", "אֶת", "יִשְׂרָאֵל.", "אָמַר", "לוֹן", "אַרְפּוּנוֹן", "דְּמִדִּידְהוֹן", "אִינּוּן", "אָכְלִין."]

inductive Recipient1223 where
  | dogs | customers
  deriving DecidableEq
open Recipient1223
abbrev prescribed1223 := dogs
abbrev actual1223 := customers
abbrev diverted1223 (recipient : Recipient1223) := recipient ≠ prescribed1223

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 24).take 2 = ["לְרִבִּי", "חֲנִינָה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 24).take 6 = ["לְרִבִּי", "חֲנִינָה", "מַהוּ", "מִירְמִיתֵיהּ", "מִן", "קוֹמֵיהוֹן."] ∧
     (words.drop 33).take 8 = ["וּבָשָׂר", "בַּשָּׂדֶה", "טְרֵיפָה", "לֹא", "תֹאכֵלוּ", "לַכֶּלֶב", "תַּשְׁלִיכוּן", "אוֹתוֹ."] ∧
     (words.drop 41).take 8 = ["וְזֶה", "הָיָה", "גוֹזֵל", "אֶת", "הַכְּלָבִים", "וּמַאֲכִיל", "אֶת", "יִשְׂרָאֵל."]) ∧
    (prescribed1223 = dogs ∧ actual1223 = customers ∧ diverted1223 actual1223) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Recipient1223) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 41).take 14 = ["וְזֶה", "הָיָה", "גוֹזֵל", "אֶת", "הַכְּלָבִים", "וּמַאֲכִיל", "אֶת", "יִשְׂרָאֵל.", "אָמַר", "לוֹן", "אַרְפּוּנוֹן", "דְּמִדִּידְהוֹן", "אִינּוּן", "אָכְלִין."]) ∧
    ((r = prescribed1223 ∧ r ≠ actual1223) ↔ r = dogs) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.HaninaAndTheButcherOfSepphoris
