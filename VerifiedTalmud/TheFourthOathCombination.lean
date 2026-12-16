import VerifiedTalmud.Catalog
/-! 7:1:9. Read the first oath as the one added. Follow the aligned punctuation in reserving the fourth combination. None marks a question, leaving open the distinction between collecting and avoiding payment. The preceding Hebrew ואינו משלם differs from the English “and pays”. -/
namespace Talmud.TheFourthOathCombination
open Catalog

def words : List String := ["מָהוּ", "לְגַלְגֵּל", "שְׁבוּעַת", "תּוֹרָה", "עַל", "שְׁבוּעַת", "תּוֹרָה.", "נִישְׁמְעִינָהּ", "מִן", "הָדָא.", "מְגַלְגְּלִין", "שְׁבוּעַת", "תּוֹרָה", "עַל", "שְׁבוּעַת", "תּוֹרָה.", "שְׁבוּעַת", "תַּקָּנָה", "עַל", "שְׁבוּעַת", "תַּקָּנָה.", "שְׁבוּעַת", "תּוֹרָה", "עַל", "שְׁבוּעַת", "תַּקָּנָה.", "שְׁבוּעַת", "תַּקָּנָה", "עַל", "שְׁבוּעַת", "תּוֹרָה.", "תַּמָּן", "זֶה", "נִשְׁבָּע", "וְאֵינוֹ", "מְשַׁלֵּם.", "בְּרַם", "הָכָא", "זֶה", "נִשְׁבָּע", "וְנוֹטֵל.", "וְזֶה", "נִשְׁבָּע", "וְאֵינוֹ", "מְשַׁלֵּם."]

abbrev rollover1208 (addedBiblical baseBiblical : Bool) : Option Bool := if !addedBiblical && baseBiblical then none else some true

theorem textualCase (a b : Bool) :
    ((words.drop 10).take 16 = ["מְגַלְגְּלִין", "שְׁבוּעַת", "תּוֹרָה", "עַל", "שְׁבוּעַת", "תּוֹרָה.", "שְׁבוּעַת", "תַּקָּנָה", "עַל", "שְׁבוּעַת", "תַּקָּנָה.", "שְׁבוּעַת", "תּוֹרָה", "עַל", "שְׁבוּעַת", "תַּקָּנָה."]) ∧
    (rollover1208 a b = some true ↔ a = true ∨ b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence  :
    ((words.drop 21).take 10 = ["שְׁבוּעַת", "תּוֹרָה", "עַל", "שְׁבוּעַת", "תַּקָּנָה.", "שְׁבוּעַת", "תַּקָּנָה", "עַל", "שְׁבוּעַת", "תּוֹרָה."] ∧
     (words.drop 36).take 9 = ["בְּרַם", "הָכָא", "זֶה", "נִשְׁבָּע", "וְנוֹטֵל.", "וְזֶה", "נִשְׁבָּע", "וְאֵינוֹ", "מְשַׁלֵּם."]) ∧
    (rollover1208 true false = some true ∧ rollover1208 false true = none ∧ rollover1208 false true ≠ some false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheFourthOathCombination
