import VerifiedTalmud.Catalog
/-! 10:1:10. A true flag marks Rabbi Yehuda, whose measure is enough to mix a cup. Take q as a quarter of the tetarton t. The identification of these units is not modeled. -/
namespace Talmud.CupMeasureDispute
open Catalog

def words : List String := ["רִבִּי", "יוּסֵה", "בֵּירִבִּי", "בּוּן", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "דְּרִבִּי", "[יוּדָא]", "הִיא.", "דְּתַנֵּי.", "מַּיִם", "כְּדֵי", "גְמִיָיה.", "רִבִּי", "יוּדָה", "אוֹמֵר.", "כְּדֵי", "מְזִיגַת", "(הַכּוֹס)", "[הַמּוֹזֵג]", "מְזוּג", "בְּכַמָּה.", "נִישְׁמְעִינָהּ", "מִן", "הָדָא.", "מַּיִם", "כְּדֵי", "גְמִיָיה.", "רִבִּי", "יוּדָה", "אוֹמֵר.", "כְּדֵי", "מְזִיגַת", "הַכּוֹס.", "יַיִן", "כְּדֵי", "גְמִיָיה.", "רִבִּי", "יוּדָה", "אוֹמֵר.", "כְּדֵי", "מְזִיגַת", "הַכּוֹס.", "כַּמָּה", "הוּא", "שִׁיעוּרָן", "שֶׁלְּכוֹסוּת.", "רִבִּי", "מָנָא", "אָמַר.", "טֶיטַרְטוֹן", "וּרְבִיעַ."]

abbrev sipMeasure (yehuda : Bool) := !yehuda

def inPassage (p : Person) : Bool :=
  if p = «rebbi-yose-b-rebbu-abun» then decide ((words.drop 1).take 3 = ["יוּסֵה", "בֵּירִבִּי", "בּוּן"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 1 = ["יוֹחָנָן."]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 15).take 2 = ["יוּדָה", "אוֹמֵר."]) else
  if p = «rabbi-mana-(ii)» then decide ((words.drop 49).take 1 = ["מָנָא"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-mana-(ii)» = true ∧
     (words.drop 11).take 3 = ["מַּיִם", "כְּדֵי", "גְמִיָיה."] ∧
     (words.drop 32).take 3 = ["כְּדֵי", "מְזִיגַת", "הַכּוֹס."]) ∧
    (sipMeasure y = true ↔ y = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (t q : Nat) :
    (inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-mana-(ii)» = true ∧
     (words.drop 51).take 2 = ["טֶיטַרְטוֹן", "וּרְבִיעַ."]) ∧
    (t = 4*q → t + q = 5*q) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.CupMeasureDispute
