import VerifiedTalmud.Catalog
/-! 3:5:16. Rav Jehudah in the name of Rav rules that practice follows Rebbi Jehudah. Rav and Rebbi Jehudah, written with a trailing period, are left unnamed here. View 1 is that of the Rabbis, view 2 that of Rebbi Jehudah; practice follows view 2. -/
namespace Talmud.PracticeFollowsRebbiJehudah
open Catalog

def words : List String := ["רַב", "יְהוּדָה", "בְשֵׁם", "רַב.", "הֲלָכָה", "כְרִבִּי", "יְהוּדָה."]

abbrev reporter (p : Person) : Bool := decide (p = «rav-yehudah-b-yechezkel»)
abbrev practice : Nat := 2

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 0).take 2 = ["רַב", "יְהוּדָה"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 0).take 3 = ["רַב", "יְהוּדָה", "בְשֵׁם"]) ∧
    (reporter «rav-yehudah-b-yechezkel» = true ∧ practice = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 4).take 2 = ["הֲלָכָה", "כְרִבִּי"]) ∧
    (practice = 2 ∧ practice ≠ 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PracticeFollowsRebbiJehudah
