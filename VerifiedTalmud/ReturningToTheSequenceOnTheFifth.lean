import VerifiedTalmud.Catalog
/-! 3:5:1. Index the sequence by the ordinals used here. The preceding first reading falls outside this excerpt. Test the explicit boundary before applying a separate calendrical interruption. Unspecified slots have no entry. -/
namespace Talmud.ReturningToTheSequenceOnTheFifth
open Catalog

def words : List String := ["משנה:", "בַּשְּׁנִיָיה", "זָכוֹר.", "בַּשְּׁלִישִׁית", "פָּרָה", "אֲדוּמָּה.", "בָּרְבִיעִית", "הַחֹדֶשׁ", "הַזֶּה", "לָכֶם.", "בַּחֲמִישִׁית", "חוֹזְרִין", "לִכְסִדְרָן.", "לַכֹּל", "מַפְסִיקִין", "לְרָאשֵׁי", "חֳדָשִׁים", "לַחֲנוּכָּה", "וּלְפוּרִים", "בַּתַעֲנִיּוֹת", "וּבַמַּעֲמָדוֹת", "וּבְיוֹם", "הַכִּפּוּרִים."]

inductive Reading1122 where
  | remember | cow | month | ordinary
  deriving DecidableEq
open Reading1122
def order1122 : Nat → Option Reading1122
  | 2 => some remember
  | 3 => some cow
  | 4 => some month
  | 5 => some ordinary
  | _ => none

theorem textualCase  :
    ((words.drop 1).take 9 = ["בַּשְּׁנִיָיה", "זָכוֹר.", "בַּשְּׁלִישִׁית", "פָּרָה", "אֲדוּמָּה.", "בָּרְבִיעִית", "הַחֹדֶשׁ", "הַזֶּה", "לָכֶם."]) ∧
    ([order1122 2, order1122 3, order1122 4] = [some remember, some cow, some month] ∧ [order1122 2, order1122 3, order1122 4].Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 7 = ["בָּרְבִיעִית", "הַחֹדֶשׁ", "הַזֶּה", "לָכֶם.", "בַּחֲמִישִׁית", "חוֹזְרִין", "לִכְסִדְרָן."]) ∧
    (order1122 4 ≠ some ordinary ∧ order1122 5 = some ordinary) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ReturningToTheSequenceOnTheFifth
