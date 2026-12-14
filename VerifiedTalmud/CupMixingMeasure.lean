import VerifiedTalmud.Catalog
/-! 8:1:4. A true first flag selects Rabbi Yehuda. The second flag distinguishes wine from water. The teaching gives him the same measure for water and for wine. -/
namespace Talmud.CupMixingMeasure
open Catalog

def words : List String := ["רִבִּי", "יוּסֵה", "בֵּרִבִּי", "בּוּן", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "דְּרִבִּי", "יְהוּדָה", "הִיא.", "דְּתַנֵּי.", "מַּיִם", "כְּדֵי", "גְמִיָיה.", "רִבִּי", "יוּדָה", "אוֹמֵר.", "כְּדֵי", "מְזִיגַת", "הַכּוֹס.", "יַיִן", "כְּדֵי", "גְמִיָיה.", "רִבִּי", "יוּדָה", "אוֹמֵר.", "כְּדֵי", "מְזִיגַת", "הַכּוֹס.", "מָזוּג", "בְּכַמָּה.", "נִישְׁמְעִינָהּ", "מִן", "הָדָא.", "מַּיִם", "כְּדֵי", "גְמִיָיה.", "רִבִּי", "יְהוּדָה", "אוֹמֵר.", "כְּדֵי", "מְזִיגַת", "הַכּוֹס.", "יַיִן", "כְּדֵי", "גְמִיָיה.", "רִבִּי", "יְהוּדָה", "אוֹמֵר.", "כְּדֵי", "מְזִיגַת", "הַכּוֹס.", "הָדָא", "אָמְרָה.", "מָזוּג.", "אֲפִילוּ", "בְּכַמָּה", "כוֹסוֹת.", "כַּמָּה", "הוּא", "שִׁיעוּרָן", "שֶׁלְּכוֹסוּת.", "רִבִּי", "אָבוּן", "אָמַר.", "טֶיטְרַטין", "וּרְבִיעַ."]

abbrev cupMeasure (yehuda _wine : Bool) := yehuda

def inPassage (p : Person) : Bool :=
  if p = «rebbi-yose-b-rebbu-abun» then decide ((words.drop 1).take 3 = ["יוּסֵה", "בֵּרִבִּי", "בּוּן"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 1 = ["יוֹחָנָן."]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 15).take 1 = ["יוּדָה"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 11).take 3 = ["מַּיִם", "כְּדֵי", "גְמִיָיה."]) ∧
    (cupMeasure false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (y a b : Bool) :
    (inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 14).take 6 = ["רִבִּי", "יוּדָה", "אוֹמֵר.", "כְּדֵי", "מְזִיגַת", "הַכּוֹס."]) ∧
    (cupMeasure y a = cupMeasure y b) := by
  refine ⟨by decide, ?_⟩
  cases y <;> cases a <;> cases b <;> decide

end Talmud.CupMixingMeasure
