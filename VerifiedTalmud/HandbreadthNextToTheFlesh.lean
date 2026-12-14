import VerifiedTalmud.Catalog
/-! 123a:9–10. The first flag marks the handbreadth of hide next to the flesh, the second the view of Rabbi Asi. Rav holds all flayed hide pure; Rabbi Asi holds the handbreadth next to the flesh impure, since it serves as a handle. The baraita’s “one who touches the flayed hide is pure” may exclude the handbreadth next to the flesh. The flags mark flayed hide and that handbreadth. -/
namespace Talmud.HandbreadthNextToTheFlesh
open Catalog

def paragraph9 : List String := ["אמר", "רב", "טהור", "המופשט", "רבי", "אסי", "אמר", "טפח", "הסמוך", "לבשר", "טמא"]
def paragraph10 : List String := ["מיתיבי", "המפשיט", "כשיעור", "הזה", "מכאן", "ואילך", "הנוגע", "במופשט", "טהור", "מאי", "לאו", "אפי'", "בטפח", "הסמוך", "לבשר", "לא", "לבד", "מטפח", "הסמוך", "לבשר"]

def words : List String := paragraph9 ++ paragraph10
abbrev impureTouch (nearHandbreadth asiView : Bool) := asiView && nearHandbreadth
abbrev pureBeyond (flayed nearHandbreadth : Bool) := flayed && !nearHandbreadth

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 3 = ["אמר", "רב", "טהור"]) else
  if p = «rabbi-assi» then decide ((words.drop 4).take 4 = ["רבי", "אסי", "אמר", "טפח"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 7).take 4 = ["טפח", "הסמוך", "לבשר", "טמא"]) ∧
    (impureTouch n false = false ∧ impureTouch n true = n) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (n : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 27).take 4 = ["לבד", "מטפח", "הסמוך", "לבשר"]) ∧
    (pureBeyond true n = !n ∧ pureBeyond false n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.HandbreadthNextToTheFlesh
