import VerifiedTalmud.Catalog
/-! 8:3:7. Count Isaac’s response and the recalled report on uncovered cooked wine separately. This is textual analysis only. Count the recollected ruling and exclude the earlier unresolved question about carenum from definite reports. -/
namespace Talmud.RecollectionAfterConsultingIsaac
open Catalog

def words : List String := ["בָּעוּן", "קוֹמֵי", "רִבִּי", "אַבָּהוּ", "יַיִן", "שֶׁנִּתְבַּשֵּׁל", "שֶׁנִּתְגַּלֶּה", "מַהוּ.", "אָמַר", "לוֹן", "קָרֵינָה", "צְרִיכָה", "לְרִבִּי", "יוֹחָנָן", "וְאַתּוּן", "שְׁאָלוּן", "לִי", "לֹא", "כָּל", "שֶׁכֵּן", "יַיִן", "מְבוּשָּׁל.", "עָאַל", "שָׁאַל", "לְרִבִּי", "יִצְחָק", "אָמַר", "לֵיהּ", "אָסוּר.", "אִינְהָר", "רִבִּי", "אַבָּהוּ", "דְּאָמַר", "רִבִּי", "יוֹחָנָן", "אָסוּר."]

abbrev reports (consulted remembered : Bool) : Nat := (if consulted then 1 else 0) + (if remembered then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 2).take 2 = ["רִבִּי", "אַבָּהוּ"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 33).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  if p = «rabbi-yitzhak» then decide ((words.drop 24).take 2 = ["לְרִבִּי", "יִצְחָק"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     (words.drop 22).take 7 = ["עָאַל", "שָׁאַל", "לְרִבִּי", "יִצְחָק", "אָמַר", "לֵיהּ", "אָסוּר."] ∧
     (words.drop 29).take 7 = ["אִינְהָר", "רִבִּי", "אַבָּהוּ", "דְּאָמַר", "רִבִּי", "יוֹחָנָן", "אָסוּר."]) ∧
    (reports true true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     (words.drop 10).take 4 = ["קָרֵינָה", "צְרִיכָה", "לְרִבִּי", "יוֹחָנָן"] ∧
     (words.drop 29).take 7 = ["אִינְהָר", "רִבִּי", "אַבָּהוּ", "דְּאָמַר", "רִבִּי", "יוֹחָנָן", "אָסוּר."]) ∧
    (reports c true = reports c false + 1) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.RecollectionAfterConsultingIsaac
