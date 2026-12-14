import VerifiedTalmud.Catalog
/-! 7:5:3. The flags record whether the meat and the altar portions remain fit. The case is explained by Rabbi Eliezer’s rule for the meal offering, that the handful is offered although nothing remains. The speaker written only as “Rabbi” is not identified. -/
namespace Talmud.BloodWithoutMeatOrParts
open Catalog

def words : List String := ["פְּשִׁיטָא", "דָא", "מִילְּתַא.", "נִטְמָא", "הַבָּשָׂר", "וְהָאֵימוֹרִין", "קַיָימִין.", "זוֹרֵק", "אֶת", "הַדָּם", "עַל", "[הָאֵימוֹרִין.", "נִטְמָא", "הָאֵימוֹרִין", "וְהַבָּשָׂר", "קַיָים.", "זוֹרֵק", "אֶת", "הַדָּם", "עַל]", "הַבָּשָׂר.", "נִיטְמָא", "הַבָּשָׂר", "וְאָבְדוּ", "הָאֵימוֹרִין.", "אָמַר", "רִבִּי", "שַׁמַּי.", "וְהָהֵן", "קיימין", "לֹא", "כְמִי", "שֶׁנִּיטְמָא", "הַבָּשָׂר", "וְאָבְדוּ", "הָאֵימוֹרִין", "הוּא.", "אַתְּ", "אָמַר", "קוֹמֵץ.", "אוֹף", "הָכָא", "זוֹרֵק.", "אָמַר", "רִבִּי.", "תִּיפְתָּר", "כְּרִבִּי", "לִיעֶזֶר.", "דְּרִבִּי", "לִיעֶזֶר", "אָמַר.", "אַף", "עַל", "פִּי", "שֶׁאֵין", "שְׁיֵרִים", "יֵשׁ", "קוֹמֶץ."]

abbrev sprinkle (meatFit partsFit : Bool) := meatFit || partsFit
abbrev sprinkleE (meatFit partsFit likeEliezer : Bool) := meatFit || partsFit || likeEliezer

def inPassage (p : Person) : Bool :=
  if p = «rebbi-shammai» then decide ((words.drop 25).take 3 = ["אָמַר", "רִבִּי", "שַׁמַּי."]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 48).take 3 = ["דְּרִבִּי", "לִיעֶזֶר", "אָמַר."]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rebbi-shammai» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 3).take 3 = ["נִטְמָא", "הַבָּשָׂר", "וְהָאֵימוֹרִין"]) ∧
    (sprinkle false p = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (e : Bool) :
    (inPassage «rebbi-shammai» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 51).take 6 = ["אַף", "עַל", "פִּי", "שֶׁאֵין", "שְׁיֵרִים", "יֵשׁ"]) ∧
    (sprinkleE false false e = true ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.BloodWithoutMeatOrParts
