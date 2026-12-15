import VerifiedTalmud.Catalog
/-! 6:1:6. The flags mark wine and a processed fruit. Rebbi Jacob bar Zavdi in the name of Rebbi Abbahu: olive oil keeps the blessing of its fruit, “Creator of the fruit of the tree”. The mishna excepts only wine, which is changed and gets a blessing of its own; everything else keeps the blessing of its source even if crushed. Rebbi Zeira is the catalog’s Rav Zera, whose aliases include the Jerusalem Talmud spelling. -/
namespace Talmud.OliveOilAndTheBlessingOfWine
open Catalog

def words : List String := ["רִבִּי", "יַעֲקֹב", "בַּר", "זַבְדִּי", "בְּשֵׁם", "רִבִּי", "אַבָּהוּ", "שֶׁמֶן", "זַיִת", "אוֹמֵר", "עָלָיו", "בּוֹרֵא", "פְּרִי", "הָעֵץ.", "אָמַר", "רִבִּי", "חִיָיא", "בַּר", "פַּפָּא", "קוֹמֵי", "רִבִּי", "זְעִירָא", "וּמַתְנִיתָא", "אָ‍מְרָה", "כֵן.", "חוּץ", "מִן", "הַיַּיִן", "שֶׁעַל", "הַיַּיִן", "הוּא", "אוֹמֵר", "בּוֹרֵא", "פְרִי", "הַגֶּפֶן.", "וְיַיִן", "לָאו", "שָׁחוּק", "הוּא.", "לָא", "מַר", "אֶלָּא", "חוּץ", "מִן", "הַיַּיִן", "הָא", "שְׁאָר", "כָּל", "הַדְּבָרִים", "אַף", "עַל", "פִּי", "שֶׁשְּׁחוּקִין", "בְּעֵיינָן", "הֵן."]

abbrev keepsBlessing (isWine processed : Bool) : Bool := !isWine || !processed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yaakov-b-zavdi» then decide ((words.drop 0).take 4 = ["רִבִּי", "יַעֲקֹב", "בַּר", "זַבְדִּי"]) else
  if p = «rabbi-abahu» then decide ((words.drop 5).take 2 = ["רִבִּי", "אַבָּהוּ"]) else
  if p = «rebbi-hiyya-b-pappus» then decide ((words.drop 15).take 4 = ["רִבִּי", "חִיָיא", "בַּר", "פַּפָּא"]) else
  if p = «rav-zera» then decide ((words.drop 20).take 2 = ["רִבִּי", "זְעִירָא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-yaakov-b-zavdi» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rebbi-hiyya-b-pappus» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 7).take 6 = ["שֶׁמֶן", "זַיִת", "אוֹמֵר", "עָלָיו", "בּוֹרֵא", "פְּרִי"]) ∧
    (keepsBlessing false p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    (inPassage «rabbi-yaakov-b-zavdi» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rebbi-hiyya-b-pappus» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 25).take 9 = ["חוּץ", "מִן", "הַיַּיִן", "שֶׁעַל", "הַיַּיִן", "הוּא", "אוֹמֵר", "בּוֹרֵא", "פְרִי"]) ∧
    (keepsBlessing true true = false ∧ keepsBlessing true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OliveOilAndTheBlessingOfWine
