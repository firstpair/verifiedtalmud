import VerifiedTalmud.Catalog
/-! 7:5:6. The flags mark holding the cup in the right hand, raising it a handbreadth above the table and looking at it. Since the first generations asked only whether the left may help, the right must hold it. The flags are as above. The hand must be a handbreadth above the table and he must look at the cup; all three together make it proper. -/
namespace Talmud.LeftHandAndTheCupOfBlessing
open Catalog

def words : List String := ["רִבִּי", "יִרְמְיָה", "בְשֵׁם", "רִבִּי", "יוֹחָנָן", "רִאשׁוֹנִים", "הָיוּ", "שׁוֹאֲלִין", "שְׂמֹאל", "מַהוּ", "שֶׁתְּסַיֵיעַ", "לִימִין", "בְּכוֹס", "שֶׁל", "בְּרָכָה.", "אַתְּ", "שְׁמַע", "מִינָּהּ", "תְּלָת.", "אַתְּ", "שְׁמַע", "שֶׁהוּא", "צָרִיךְ", "לְתוֹפְסוֹ", "בִּימִין.", "וְצָרִיךְ", "שֶׁתְּהֵא", "יָדוֹ", "גְבוֹהָה", "מִן", "הַשּׁוּלְחָן", "טֶפַח.", "צָרִיךְ", "שֶׁנּוֹתֵן", "עֵינָיו", "בּוֹ."]

abbrev cupProper (rightHand raisedHandbreadth looks : Bool) := rightHand && raisedHandbreadth && looks

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 0).take 3 = ["רִבִּי", "יִרְמְיָה", "בְשֵׁם"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 3 = ["בְשֵׁם", "רִבִּי", "יוֹחָנָן"]) else
  false

theorem textualCase (h l : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 19).take 6 = ["אַתְּ", "שְׁמַע", "שֶׁהוּא", "צָרִיךְ", "לְתוֹפְסוֹ", "בִּימִין."]) ∧
    (cupProper false h l = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases l <;> decide

theorem consequence (h l : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 25).take 11 = ["וְצָרִיךְ", "שֶׁתְּהֵא", "יָדוֹ", "גְבוֹהָה", "מִן", "הַשּׁוּלְחָן", "טֶפַח.", "צָרִיךְ", "שֶׁנּוֹתֵן", "עֵינָיו", "בּוֹ."]) ∧
    (cupProper true true true = true ∧ cupProper true false l = false ∧ cupProper true h false = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases l <;> decide

end Talmud.LeftHandAndTheCupOfBlessing
