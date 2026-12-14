import VerifiedTalmud.Catalog
/-! 60b:1. The first flag marks a lengthwise split, the second use for drinking. He permitted selling the wine to gentiles, not drinking it. The two names are alternative attributions; both are listed. The flags are as above. Across the width the gentile only weighs it down like a brick, so it is permitted even for drinking. -/
namespace Talmud.BarrelSplitLengthwise
open Catalog

def words : List String := ["דאיפקעה", "לאורכה", "אידרי", "ההוא", "עובד", "כוכבים", "חבקה", "שרייה", "רפרם", "בר", "פפא", "ואי", "תימא", "רב", "הונא", "בריה", "דרב", "יהושע", "לזבוני", "לעובדי", "כוכבים", "וה\"מ", "דפקעה", "לאורכה", "אבל", "לפותייה", "אפילו", "בשתיה", "שרי", "מ\"ט", "מעשה", "לבינה", "קעביד"]

abbrev allowed (lengthwise drinking : Bool) := !lengthwise || !drinking

def inPassage (p : Person) : Bool :=
  if p = «rafram-(i)» then decide ((words.drop 7).take 4 = ["שרייה", "רפרם", "בר", "פפא"]) else
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 13).take 5 = ["רב", "הונא", "בריה", "דרב", "יהושע"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rafram-(i)» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 11).take 10 = ["ואי", "תימא", "רב", "הונא", "בריה", "דרב", "יהושע", "לזבוני", "לעובדי", "כוכבים"]) ∧
    (allowed true false = true ∧ allowed true true = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «rafram-(i)» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 24).take 5 = ["אבל", "לפותייה", "אפילו", "בשתיה", "שרי"]) ∧
    (allowed false d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.BarrelSplitLengthwise
