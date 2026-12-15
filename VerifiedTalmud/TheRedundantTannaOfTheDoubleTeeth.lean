import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 39a:12. The first flag marks that the baraita asks without answering (“what is it saying?”), the second that Rabbi Yehoshua ben Kafuzai repeats the first tanna (“and furthermore”). Both hold, so there are two difficulties. The flag marks that the first tanna treats a blemish of the double teeth as concealed. Rabbi Yehoshua ben Kafuzai holds the same, so his view agrees exactly when the first tanna’s does. -/
namespace Talmud.TheRedundantTannaOfTheDoubleTeeth
open Catalog

def words : List String := ["מאי", "קאמר", "ותו", "רבי", "יהושע", "בן", "קפוצאי", "היינו", "תנא", "קמא"]

abbrev difficulties (unanswered redundant : Bool) : Nat := (if unanswered then 1 else 0) + (if redundant then 1 else 0)
abbrev sameView (p : Person) (firstTannaConcealed : Bool) : Bool := decide (p = «rabbi-yehoshua-b-kafuzai») && firstTannaConcealed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-kafuzai» then decide ((words.drop 3).take 4 = ["רבי", "יהושע", "בן", "קפוצאי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehoshua-b-kafuzai» = true ∧
     (words.drop 0).take 3 = ["מאי", "קאמר", "ותו"]) ∧
    (difficulties true true = 2 ∧ difficulties true false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-yehoshua-b-kafuzai» = true ∧
     (words.drop 3).take 7 = ["רבי", "יהושע", "בן", "קפוצאי", "היינו", "תנא", "קמא"]) ∧
    (sameView «rabbi-yehoshua-b-kafuzai» c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.TheRedundantTannaOfTheDoubleTeeth
