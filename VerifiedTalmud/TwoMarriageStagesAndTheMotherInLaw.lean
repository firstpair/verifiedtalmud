import VerifiedTalmud.Catalog
/-! 3:6:3. The concern is substitution to feed her daughter. Use false for the absence of suspicion in this example. Leave the underlying assessment variable. The inference concerns invariance between betrothal and marriage. -/
namespace Talmud.TwoMarriageStagesAndTheMotherInLaw
open Catalog

def words : List String := ["מַה", "חֲמוֹתוֹ", "מִן", "הָאֵירוּסִין", "אוֹ", "מִן", "הַנִּישּׂוּאִין.", "נִשְׁמְעִינָהּ", "מִן", "הָדָא", "מוֹדֶה", "רִבִּי", "יוּדָה", "בְּנוֹתֵן", "לַחֲמוֹתוֹ", "שְׁבִיעִית", "שֶׁאֵינָהּ", "חֲשׁוּדָה", "לְהַאֲכִיל", "אֶת", "בִּתָּהּ", "שְׁבִיעִית.", "שַׁנְיָיא", "הִיא", "תַּמָּן", "בֵּין", "מִן", "הָאֵירוּסִין", "בֵּין", "מִן", "הַנִּישּׂוּאִין.", "אוֹף", "הָכָא", "לָא", "שַׁנְיָיא", "בֵּין", "מִן", "הָאֵירוּסִין", "בֵּין", "מִן", "הַנִּישּׂוּאִין."]

abbrev suspect (ordinaryCase _married : Bool) := ordinaryCase

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 11).take 2 = ["רִבִּי", "יוּדָה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 10).take 12 = ["מוֹדֶה", "רִבִּי", "יוּדָה", "בְּנוֹתֵן", "לַחֲמוֹתוֹ", "שְׁבִיעִית", "שֶׁאֵינָהּ", "חֲשׁוּדָה", "לְהַאֲכִיל", "אֶת", "בִּתָּהּ", "שְׁבִיעִית."]) ∧
    (suspect false false = false ∧ suspect false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 31).take 10 = ["אוֹף", "הָכָא", "לָא", "שַׁנְיָיא", "בֵּין", "מִן", "הָאֵירוּסִין", "בֵּין", "מִן", "הַנִּישּׂוּאִין."]) ∧
    (suspect s false = suspect s true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TwoMarriageStagesAndTheMotherInLaw
