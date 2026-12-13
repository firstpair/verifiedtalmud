import VerifiedTalmud.Catalog
/-! 2:5:3. Rabbi Yose bar Abun cites periods that could not support an oath on their own. Including one requires both an existing oath and its extension. Extending an oath adds a case precisely when there is a primary oath and the added matter lacks an independent basis. -/
namespace Talmud.ExtendingAnOathToEarlierPeriods
open Catalog

def words : List String := ["מְנַיִין", "לָמְדוּ", "לְגִילְגּוּל", "שְׁבוּעָה.", "מִסּוֹטָה.", "וְאָמְרָה", "הָאִשָּׁה", "אָמֵן", "אָמֵן.", "אָמֵן", "עִם", "אִישׁ", "זֶה.", "אָמֵן", "עִם", "אִישׁ", "אַחֵר.", "עַד", "כְּדוֹן", "דְּבָרִים", "שֶׁהוּא", "רָאוּי", "לְהַשְׁבִּיעַ.", "דְּבָרִים", "שֶׁאֵינוֹ", "רָאוּי", "לְהַשְׁבִּיעַ.", "אָמַר", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן.", "נִישְׁמְעִינָהּ", "מִן", "הָדָא.", "אָמֵן", "שֶׁלֹּא", "סָטִיתִי", "אֲרוּסָה", "וּנְשׂוּאָה", "שׁוֹמֶרֶת", "יָבָם", "וּכְנוּסָה.", "אֲרוּסָה", "וְשׁוֹמרֶת", "יָבָם", "רָאוּי", "הוּא", "לְהִישְּׁבַע.", "וְתֵימַר", "מְגַלְגְּלִין.", "וְהָכָא", "מְגַלְגְּלִין."]

def canInclude (independent primary extension : Bool) := independent || (primary && extension)

def inPassage (p : Person) : Bool :=
  if p = «rebbi-yose-b-rebbu-abun» then decide ((words.drop 28).take 4 = ["רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן."]) else
  false

theorem textualCase (p e : Bool) :
    (inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 23).take 4 = ["דְּבָרִים", "שֶׁאֵינוֹ", "רָאוּי", "לְהַשְׁבִּיעַ."] ∧
     (words.drop 35).take 8 = ["אָמֵן", "שֶׁלֹּא", "סָטִיתִי", "אֲרוּסָה", "וּנְשׂוּאָה", "שׁוֹמֶרֶת", "יָבָם", "וּכְנוּסָה."]) ∧
    (canInclude false p e = true ↔ p = true ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases e <;> decide

theorem consequence (i p : Bool) :
    (inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 49).take 4 = ["וְתֵימַר", "מְגַלְגְּלִין.", "וְהָכָא", "מְגַלְגְּלִין."]) ∧
    (canInclude i p true ≠ canInclude i p false ↔ i = false ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases p <;> decide

end Talmud.ExtendingAnOathToEarlierPeriods
