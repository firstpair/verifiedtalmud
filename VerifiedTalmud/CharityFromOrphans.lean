import VerifiedTalmud.Catalog
/-! 8a:17. The first flag marks orphans. Rabba, who speaks with Abaye, is taken as Rabba bar Naḥmani. He did it to raise their standing. -/
namespace Talmud.CharityFromOrphans
open Catalog

def words : List String := ["רבה", "רמא", "צדקה", "איתמי", "דבי", "בר", "מריון", "א\"ל", "אביי", "והתני", "רב", "שמואל", "בר", "יהודה", "אין", "פוסקין", "צדקה", "על", "היתומים", "אפילו", "לפדיון", "שבוים", "אמר", "ליה", "אנא", "לאחשובינהו", "קא", "עבידנא"]

abbrev mayAssess (orphans forTheirStanding : Bool) : Bool := !orphans || forTheirStanding

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 0).take 3 = ["רבה", "רמא", "צדקה"]) else
  if p = «abaye» then decide ((words.drop 8).take 2 = ["אביי", "והתני"]) else
  if p = «rav-shmuel-b-yehudah» then decide ((words.drop 10).take 4 = ["רב", "שמואל", "בר", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-shmuel-b-yehudah» = true ∧
     (words.drop 14).take 8 = ["אין", "פוסקין", "צדקה", "על", "היתומים", "אפילו", "לפדיון", "שבוים"]) ∧
    (mayAssess true false = false ∧ mayAssess false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (o : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-shmuel-b-yehudah» = true ∧
     (words.drop 24).take 4 = ["אנא", "לאחשובינהו", "קא", "עבידנא"]) ∧
    (mayAssess o true = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.CharityFromOrphans
