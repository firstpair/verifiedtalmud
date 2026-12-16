import VerifiedTalmud.Catalog
/-! 6:4:3. The gloss replaces giving with ceding while preserving the reference to rights and subsequent carrying. The same predicate of prohibition is retained with an explicit negation. -/
namespace Talmud.CedingRightsAndTheCorrectedPredicate
open Catalog

def words : List String := ["מִי", "שֶׁנָּתַן", "רְשׁוּתוֹ", "וְהוֹצִיא.", "כֵּינִי", "מַתְנִיתָא.", "מִי", "שֶׁבִּיטֵּל", "רְשׁוּתוֹ", "וְהוֹצִיא.", "בֵּין", "שׁוֹגֵג", "בֵּין", "מֵזִיד", "הֲרֵי", "זֶה", "אוֹסֵר.", "כֵּינִי", "מַתְנִיתָא.", "אֵינוֹ", "אוֹסֵר."]

abbrev ending374 := (words.drop 2).take 2
abbrev amended374 := (words.drop 6).take 4

theorem textualCase  :
    ((words.drop 0).take 4 = ["מִי", "שֶׁנָּתַן", "רְשׁוּתוֹ", "וְהוֹצִיא."] ∧
     (words.drop 6).take 4 = ["מִי", "שֶׁבִּיטֵּל", "רְשׁוּתוֹ", "וְהוֹצִיא."]) ∧
    (words[1]? = some "שֶׁנָּתַן" ∧ amended374[1]? = some "שֶׁבִּיטֵּל" ∧ ending374 = amended374.drop 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 3 = ["הֲרֵי", "זֶה", "אוֹסֵר."] ∧
     (words.drop 19).take 2 = ["אֵינוֹ", "אוֹסֵר."]) ∧
    (words[16]? = some "אוֹסֵר." ∧ words.drop 19 = ["אֵינוֹ","אוֹסֵר."]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CedingRightsAndTheCorrectedPredicate
