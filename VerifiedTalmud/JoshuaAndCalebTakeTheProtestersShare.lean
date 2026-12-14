import VerifiedTalmud.Catalog
/-! 118b:4. The first flag marks one of the spies; the second marks the tanna who juxtaposes the protesters with the spies. The spies forfeit on every view. The flags are as before. For a protester the outcome depends only on whether the tanna juxtaposes protesters with spies, which resolves the contradiction between the two baraitot. -/
namespace Talmud.JoshuaAndCalebTakeTheProtestersShare
open Catalog

def words : List String := ["מתלוננין", "ועדת", "קרח", "לא", "היה", "להן", "חלק", "בארץ:", "והתניא", "מרגלים", "מתלוננים", "ועדת", "קרח", "יהושע", "וכלב", "נטלו", "חלקם", "לא", "קשיא", "מר", "מקיש", "מתלוננים", "למרגלים", "מר", "לא", "מקיש", "מתלוננים", "למרגלים"]

abbrev forfeitsShare (spy juxtaposed : Bool) := spy || juxtaposed

def inPassage (p : Person) : Bool :=
  if p = «joshua» then decide ((words.drop 13).take 4 = ["יהושע", "וכלב", "נטלו", "חלקם"]) else
  if p = «caleb» then decide ((words.drop 13).take 4 = ["יהושע", "וכלב", "נטלו", "חלקם"]) else
  false

theorem textualCase (j : Bool) :
    (inPassage «joshua» = true ∧
     inPassage «caleb» = true ∧
     (words.drop 8).take 9 = ["והתניא", "מרגלים", "מתלוננים", "ועדת", "קרח", "יהושע", "וכלב", "נטלו", "חלקם"]) ∧
    (forfeitsShare true j = true) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

theorem consequence (j : Bool) :
    (inPassage «joshua» = true ∧
     inPassage «caleb» = true ∧
     (words.drop 19).take 9 = ["מר", "מקיש", "מתלוננים", "למרגלים", "מר", "לא", "מקיש", "מתלוננים", "למרגלים"]) ∧
    (forfeitsShare false j = j) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

end Talmud.JoshuaAndCalebTakeTheProtestersShare
