import VerifiedTalmud.Catalog
/-! 3:7:3. Use the five and two of the House of Hillel’s reasoning. The outcome is the smaller of the two testimonies. -/
namespace Talmud.FiveIncludesTwo
open Catalog

def words : List String := ["תַּנֵּי.", "לֹא", "נֶחְלְקוּ", "רִבִּי", "יִשְׁמָעֵאל", "וְרִבִּי", "עֲקִיבָה", "עַל", "מִי", "שֶׁהָיוּ", "שְׁתֵּי", "כִיתֵּי", "עֵדִים", "מְעִידוֹת", "אוֹתוֹ", "שֶׁיְּהֵא", "נָזִיר", "כַּקַּל", "שֶׁבָּהֶן.", "וְעַל", "מַה", "נֶחְלְקוּ.", "עַל", "שְׁנֵי", "עֵדִים.", "שֶׁבֵּית", "שַׁמַּי", "אוֹמְרִים.", "נֶחְלְקָה", "הָעֵדוּת", "וְאֵין", "נְזִירוּת.", "וּבֵית", "הִלֵּל", "אוֹמְרִים.", "יֵשׁ", "בִּכְלָל", "חָמֵשׁ", "שְׁתַּיִם.", "שֶׁיְּהֵא", "נָזִיר", "שְׁתַּיִם."]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 4).take 1 = ["יִשְׁמָעֵאל"]) else
  if p = «rabbi-akiva» then decide ((words.drop 6).take 1 = ["עֲקִיבָה"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 35).take 4 = ["יֵשׁ", "בִּכְלָל", "חָמֵשׁ", "שְׁתַּיִם."]) ∧
    (a = 5 → b = 2 → b ≤ a ∧ a - b = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Nat) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 39).take 3 = ["שֶׁיְּהֵא", "נָזִיר", "שְׁתַּיִם."]) ∧
    (a = 5 → b = 2 → b < a ∧ 2 ≤ b) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.FiveIncludesTwo
