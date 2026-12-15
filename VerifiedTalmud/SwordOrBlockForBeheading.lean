import VerifiedTalmud.Catalog
/-! 7:3:1. The flags mark whose view is applied (the rabbis or Rebbi Jehudah) and that the head is cut on a block with a cleaver. For Rebbi Jehudah the sword, the government’s way, is the disfigurement; he prescribes the block. Same flags. The rabbis answer that there is no death more disfiguring than the block and cleaver, so in their view that method is the ugly one. -/
namespace Talmud.SwordOrBlockForBeheading
open Catalog

def words : List String := ["משנה:", "מִצְוַת", "הַנֶּהֱרָגִין.", "הָיוּ", "מַתִּיזִין", "אֶת", "רֹאשׁוֹ", "בַּסַּיִיף", "כְּדֶרֶךְ", "שֶׁהַמַּלְכוּת", "עוֹשָׂה.", "רִבִּי", "יְהוּדָה", "אוֹמֵר", "נִיוּוּל", "הוּא", "זֶה", "אֶלָּא", "מַנִּיחַ", "אֶת", "רֹאשׁוֹ", "עַל", "הַסַּדָּן", "וְקוֹצֵץ", "בַּקּוֹפִיץ.", "אָמְרוּ", "לוֹ", "אֵין", "מִיתָה", "מְנוּוֶּלֶת", "מִזּוֹ."]

abbrev ugly (rabbisView blockAndCleaver : Bool) : Bool := if rabbisView then blockAndCleaver else !blockAndCleaver

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 11).take 2 = ["רִבִּי", "יְהוּדָה"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 11).take 6 = ["רִבִּי", "יְהוּדָה", "אוֹמֵר", "נִיוּוּל", "הוּא", "זֶה"]) ∧
    (ugly false c = true ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 25).take 6 = ["אָמְרוּ", "לוֹ", "אֵין", "מִיתָה", "מְנוּוֶּלֶת", "מִזּוֹ."]) ∧
    (ugly true c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.SwordOrBlockForBeheading
