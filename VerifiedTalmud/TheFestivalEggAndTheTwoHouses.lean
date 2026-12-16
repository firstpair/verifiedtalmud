import VerifiedTalmud.Catalog
/-! 1:1:1. The five introductory words give the case of an egg laid on a festival. The four-word clause gives the permission of the House of Shammai. Both names identify schools here. Its five-word clause adds a negative immediately before the same final verb for eating. -/
namespace Talmud.TheFestivalEggAndTheTwoHouses
open Catalog

def words : List String := ["משנה:", "בֵּיצָה", "שֶׁנּוֹלְדָה", "בְּיוֹם", "טוֹב", "בֵּית", "שַׁמַּאי", "אוֹמְרִים", "תֵּיאָכֵל.", "וּבֵית", "הִלֵּל", "אוֹמְרִים", "לֹא", "תֵּיאָכֵל."]

abbrev clauses359 := (words.take 5, (words.drop 5).take 4, words.drop 9)

theorem textualCase  :
    ((words.drop 5).take 4 = ["בֵּית", "שַׁמַּאי", "אוֹמְרִים", "תֵּיאָכֵל."]) ∧
    (clauses359.1.length = 5 ∧ clauses359.2.1 = ["בֵּית","שַׁמַּאי","אוֹמְרִים","תֵּיאָכֵל."]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 5 = ["וּבֵית", "הִלֵּל", "אוֹמְרִים", "לֹא", "תֵּיאָכֵל."]) ∧
    (clauses359.2.2 = ["וּבֵית","הִלֵּל","אוֹמְרִים","לֹא","תֵּיאָכֵל."] ∧ clauses359.2.2.getLast? = clauses359.2.1.getLast?) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheFestivalEggAndTheTwoHouses
