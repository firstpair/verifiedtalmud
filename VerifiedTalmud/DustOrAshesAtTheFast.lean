import VerifiedTalmud.Catalog
/-! 2:1:4. The two interpretations in the discussion involving Rabbi Shmuel bar Naḥman appeal to Abraham or Isaac. Dust is acceptable only in the former. The passage leaves the allocation of explanations to speakers open. Among dust and ashes, only ashes work independently of whose merit is being recalled. Abraham’s words include both materials and the image of Isaac specifies ashes. -/
namespace Talmud.DustOrAshesAtTheFast
open Catalog

def words : List String := ["רִבִּי", "יוּדָן", "בֵּירִבִּי", "מְנַשֶּׁה", "וְרִבִּי", "שְׁמוּאֵל", "בַּר", "נַחְמָן.", "חַד", "אָמַר.", "כְּדֵי", "לְהַזְכִּיר", "זְכוּתוֹ", "שֶׁלְאַבְרָהָם.", "וְחוֹרָנָה", "אָמַר.", "כְּדֵי", "לְהַזְכִּיר", "זְכוּתוֹ", "שֶׁלְיִצְחָק.", "מָאן", "דְּאָמַר.", "כְּדֵי", "לְהַזְכִּיר", "זְכוּתוֹ", "שֶׁלְאַבְרָהָם.", "בֵּין", "עָפָר", "בֵּין", "אֵפֶר.", "עַל", "שֵׁם", "וְאָנֹכִי", "עָפָר", "וָאֵפֶר.", "מָאן", "דְּאָמַר.", "כְּדֵי", "לְהַזְכִּיר", "זְכוּתוֹ", "שֶׁלְיִצְחָק.", "וּבִלְבַד", "אֵפֶר.", "רוֹאִין", "אֶפְרוֹ", "שֶׁלְיִצְחָק", "כְּאִילּוּ", "צָבוּר", "עַל", "גַּבֵּי", "הַמִּזְבֵּחַ.", "רִבִּי", "יוּדָה", "בַּר", "פָּזִי", "כַּד", "הֲוָה", "נְפַק", "לְתַעֲנִיתָא", "הֲוָה", "אֲמַר", "קוֹמֵיהוֹן.", "אֲחִינָן.", "כָּל", "מָאן", "דְּלָא", "מָטָא", "שַׁמָּשָׁא", "לְגַבֵּיהּ", "יְסַב", "עָפָר", "וְיִתֵּן", "גַּו", "רֵישֵׁיהּ."]

def material (invokeIsaac ash : Bool) := !invokeIsaac || ash

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 4).take 4 = ["וְרִבִּי", "שְׁמוּאֵל", "בַּר", "נַחְמָן."]) else
  if p = «abraham» then decide ((words.drop 13).take 1 = ["שֶׁלְאַבְרָהָם."]) else
  if p = «isaac» then decide ((words.drop 19).take 1 = ["שֶׁלְיִצְחָק."]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «abraham» = true ∧
     inPassage «isaac» = true ∧
     (words.drop 22).take 8 = ["כְּדֵי", "לְהַזְכִּיר", "זְכוּתוֹ", "שֶׁלְאַבְרָהָם.", "בֵּין", "עָפָר", "בֵּין", "אֵפֶר."] ∧
     (words.drop 37).take 6 = ["כְּדֵי", "לְהַזְכִּיר", "זְכוּתוֹ", "שֶׁלְיִצְחָק.", "וּבִלְבַד", "אֵפֶר."]) ∧
    (material false a ≠ material true a ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «abraham» = true ∧
     inPassage «isaac» = true ∧
     (words.drop 32).take 3 = ["וְאָנֹכִי", "עָפָר", "וָאֵפֶר."] ∧
     (words.drop 43).take 8 = ["רוֹאִין", "אֶפְרוֹ", "שֶׁלְיִצְחָק", "כְּאִילּוּ", "צָבוּר", "עַל", "גַּבֵּי", "הַמִּזְבֵּחַ."]) ∧
    ((material false a && material true a) = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.DustOrAshesAtTheFast
