import VerifiedTalmud.Catalog
/-! 8:5:5. Use the two schools in 8:5:1 and the proposed analogy here. The flag marks past wording. Annual renewal defeats a mechanical transfer of the past form. Model the contrast between the yearly vintage and fire which does not renew every hour. Compare the tenses alone, leaving the number of lights outside the model. -/
namespace Talmud.RenewalOfWineAndTheFireFormula
open Catalog

def words : List String := ["עַל", "דַּעְתְּהוֹן", "דְּבֵית", "שַׁמַּאי", "אֲשֶׁר", "בָּרָא", "פְּרִי", "הַגֶּפֶן.", "עַל", "דַּעְתְּיהוֹן", "דְּבֵית", "הִלֵּל", "בּוֹרֵא", "פְּרִי", "הַגֶּפֶן.", "יַיִן", "מִתְחַדֵּשׁ", "בְּכָל", "שָׁנָה", "וְשָׁנָה.", "הָאֵשׁ", "אֵינוֹ", "מִתְחַדֵּשׁ", "בְּכָל", "שָּׁעָה."]

abbrev past1775 (shammai renewed : Bool) := shammai && !renewed

theorem textualCase (s : Bool) :
    ((words.drop 0).take 8 = ["עַל", "דַּעְתְּהוֹן", "דְּבֵית", "שַׁמַּאי", "אֲשֶׁר", "בָּרָא", "פְּרִי", "הַגֶּפֶן."] ∧
     (words.drop 8).take 7 = ["עַל", "דַּעְתְּיהוֹן", "דְּבֵית", "הִלֵּל", "בּוֹרֵא", "פְּרִי", "הַגֶּפֶן."]) ∧
    (past1775 s false ≠ past1775 s true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (r : Bool) :
    ((words.drop 15).take 5 = ["יַיִן", "מִתְחַדֵּשׁ", "בְּכָל", "שָׁנָה", "וְשָׁנָה."] ∧
     (words.drop 20).take 5 = ["הָאֵשׁ", "אֵינוֹ", "מִתְחַדֵּשׁ", "בְּכָל", "שָּׁעָה."]) ∧
    (past1775 true r ≠ past1775 false r ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.RenewalOfWineAndTheFireFormula
