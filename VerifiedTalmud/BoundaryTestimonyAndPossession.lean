import VerifiedTalmud.Catalog
/-! 2:10:4. If monetary use is allowed, the argument still needs both the known boundary description and identification of its location. Reuben and Simeon are hypothetical parties. The field is held by Simeon. With both location premises supplied the proposed transfer to Reuben depends on the open question of monetary use. -/
namespace Talmud.BoundaryTestimonyAndPossession
open Catalog

def words : List String := ["מָהוּ", "לְהוֹצִיא", "מָמוֹן", "מִתּוֹךְ", "עֵדוּתָן.", "הֵיךְ", "עֲבִידָא.", "הָיוּ", "הַכֹּל", "יוֹדְעִין", "עַד", "שְׂדֵה", "רְאוּבֵן", "תְּחוּם", "שַׁבָּת.", "וּבָאוּ", "וְאָמְרוּ.", "עַד", "כָּאן", "הָיִינוּ", "בָאִין", "בַּשַּׁבָּת.", "וְנִמְצֵאת", "הַשָּׂדֶה", "שֶׁלְּשִׁמְעוֹן.", "מָהוּ", "מֵפִיקְתָהּ", "מִן", "שִׁמְעוֹן", "וּמַחֲזִרָתָהּ", "לִרְאוּבֵן."]

abbrev transfer381 (known identified monetary : Bool) := known && identified && monetary

theorem textualCase (k i : Bool) :
    ((words.drop 7).take 8 = ["הָיוּ", "הַכֹּל", "יוֹדְעִין", "עַד", "שְׂדֵה", "רְאוּבֵן", "תְּחוּם", "שַׁבָּת."] ∧
     (words.drop 17).take 5 = ["עַד", "כָּאן", "הָיִינוּ", "בָאִין", "בַּשַּׁבָּת."]) ∧
    (transfer381 k i true = true ↔ k = true ∧ i = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases i <;> decide

theorem consequence (m : Bool) :
    ((words.drop 25).take 6 = ["מָהוּ", "מֵפִיקְתָהּ", "מִן", "שִׁמְעוֹן", "וּמַחֲזִרָתָהּ", "לִרְאוּבֵן."]) ∧
    (transfer381 true true m = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.BoundaryTestimonyAndPossession
