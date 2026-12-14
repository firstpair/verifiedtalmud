import VerifiedTalmud.Catalog
/-! 2:4:4. A true flag means the prohibition rests on suspicion. A true flag marks the reason of suspicion, a false flag the reason drawn from building, where a son continues his father’s work. -/
namespace Talmud.PlantedSonKeeps
open Catalog

def words : List String := ["נְטָעוֹ", "וּמֵת", "בְּנוֹ", "מַהוּ", "שֶׁיְּהֵא", "מוּתָּר", "לְקַיְימוֹ.", "תַּנֶּה", "רִבִּי", "יַעֲקֹב", "בַּר", "אַבַּיי", "דְּבַר", "דְּלָיָיה", "נְטָעוֹ", "וּמֵת", "בְּנוֹ", "אָסוּר", "לְקַיְימוֹ.", "וָאַתְיָא", "כְּמָאן", "דְּאָמַר", "מִפְּנֵי", "הֶחָשָׁד", "אֲבָל", "מִפְּנֵי", "הַבִּנְיַין", "אַב", "בְּנוֹ", "בוֹנֶה."]

abbrev sonMayKeep (suspicion : Bool) := !suspicion

def inPassage (p : Person) : Bool :=
  if p = «rebbi-jacob-b-abbaya» then decide ((words.drop 9).take 3 = ["יַעֲקֹב", "בַּר", "אַבַּיי"]) else
  false

theorem textualCase  :
    (inPassage «rebbi-jacob-b-abbaya» = true ∧
     (words.drop 14).take 5 = ["נְטָעוֹ", "וּמֵת", "בְּנוֹ", "אָסוּר", "לְקַיְימוֹ."]) ∧
    (sonMayKeep true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rebbi-jacob-b-abbaya» = true ∧
     (words.drop 22).take 8 = ["מִפְּנֵי", "הֶחָשָׁד", "אֲבָל", "מִפְּנֵי", "הַבִּנְיַין", "אַב", "בְּנוֹ", "בוֹנֶה."]) ∧
    (sonMayKeep s = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.PlantedSonKeeps
