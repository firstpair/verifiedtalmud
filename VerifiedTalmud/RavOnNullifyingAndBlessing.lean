import VerifiedTalmud.Catalog
/-! 2:2:5–6. The flags mark that leaven is unknown to the owner and that it is known to him. The declaration nullifies leaven he does not know of. The flags mark that the blessing names elimination and that it names nullification. Rav’s text names the precept of eliminating leaven. -/
namespace Talmud.RavOnNullifyingAndBlessing
open Catalog

def paragraph5 : List String := ["רַב", "אָמַר.", "צָרִיךְ", "לוֹמַר.", "כָּל", "חָמֵץ", "שֶׁיֵּשׁ", "לִי", "בְתוֹךְ", "בֵּיתִי", "וְאֵינִי", "יוֹדֵעַ", "בוֹ", "יִבָּטֵל."]
def paragraph6 : List String := ["רַב", "אָמַר.", "צָרִיךְ", "לוֹמַר.", "אֲשֶׁר", "קִידְּשָׁנוּ", "בְמִצְוֹתָיו", "וְצִיוָּנוּ", "עַל", "מִצְוַת", "בִּיעוּר", "חָמֵץ."]

def words : List String := paragraph5 ++ paragraph6
abbrev nullifies (unknownLeaven knownLeaven : Bool) : Bool := unknownLeaven && !knownLeaven
abbrev blessingTopic (elimination nullification : Bool) : Bool := elimination && !nullification

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 1 = ["רַב"]) else
  false

theorem textualCase (u k : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 4).take 10 = ["כָּל", "חָמֵץ", "שֶׁיֵּשׁ", "לִי", "בְתוֹךְ", "בֵּיתִי", "וְאֵינִי", "יוֹדֵעַ", "בוֹ", "יִבָּטֵל."]) ∧
    (nullifies u k = true ↔ u = true ∧ k = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases k <;> decide

theorem consequence (e n : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 22).take 4 = ["עַל", "מִצְוַת", "בִּיעוּר", "חָמֵץ."]) ∧
    (blessingTopic e n = true → e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases n <;> decide

end Talmud.RavOnNullifyingAndBlessing
