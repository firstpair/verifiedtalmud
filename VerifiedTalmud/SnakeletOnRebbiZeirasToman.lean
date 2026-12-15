import VerifiedTalmud.Catalog
/-! 2:3:12. He put his hand on the food; the flags mark his hand on it and the light being on. The JT רבי זעירא is the catalog’s Rabbi Zeira. A snakelet like a hair curled around the food; a hand on the food in the dark did not keep it safe, and he rebuked it. -/
namespace Talmud.SnakeletOnRebbiZeirasToman
open Catalog

def words : List String := ["מִתְנַמְנֵם", "הֲוָה.", "רִבִּי", "זְעִירָא", "הֲוָה", "יְתִיב", "אֲכִיל", "בְּרַמְשָׁא.", "אִיטְפֵי", "בּוּצִינָּא", "יְיַב", "יָדֵיהּ", "עַל", "תּוּמַנְתָּא.", "אַדְלְקוֹן", "בּוּצִינָּא", "אַשְׁכְּחוֹן", "אָהֵן", "שְׁפִיפוֹנָא", "שֶׁהוּא", "דוֹמֶה", "לִשְׂעָרָה", "כָּרִיךְ", "עַל", "תּוּמַנְתָּה.", "אֲמַר", "לֵיהּ.", "רְשִׁיעָא.", "לָא", "הֲוִינָא", "זְהִיר", "לָךְ."]

abbrev guarded (handOnFood lightOn : Bool) : Bool := handOnFood && lightOn

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 2).take 2 = ["רִבִּי", "זְעִירָא"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 10).take 4 = ["יְיַב", "יָדֵיהּ", "עַל", "תּוּמַנְתָּא."]) ∧
    (guarded true true = true ∧ guarded h false = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (l : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 27).take 5 = ["רְשִׁיעָא.", "לָא", "הֲוִינָא", "זְהִיר", "לָךְ."]) ∧
    (guarded true false = false ∧ guarded false l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.SnakeletOnRebbiZeirasToman
