import VerifiedTalmud.Catalog
/-! 35a:12–13. The flags mark that the time of the loss is in doubt and that their view is followed. Then he is a donkey-and-camel driver, bound in both directions. The flags mark doubt and that their view is followed; Rabbi Yosei cites Avtolemos’s testimony in the name of five elders. A doubtful eiruv fails only for one who rejects their view. Rabbi Shimon (ר"ש) is Rabbi Shimon bar Yoḥai, Rabbi Yosei is Rabbi Yosei ben Ḥalafta. -/
namespace Talmud.EiruvInDoubt
open Catalog

def paragraph12 : List String := ["אם", "ספק", "ר\"מ", "ור'", "יהודה", "אומרים", "הרי", "זה", "חמר", "גמל"]
def paragraph13 : List String := ["ר'", "יוסי", "ור\"ש", "אומרים", "ספק", "עירוב", "כשר", "אמר", "ר'", "יוסי", "אבטולמוס", "העיד", "משום", "חמשה", "זקנים", "על", "ספק", "עירוב", "שכשר:"]

def words : List String := paragraph12 ++ paragraph13
abbrev restricted (doubt meirView : Bool) : Bool := doubt && meirView
abbrev validEruv (doubt yoseiView : Bool) : Bool := !doubt || yoseiView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 0).take 3 = ["אם", "ספק", "ר\"מ"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 4).take 2 = ["יהודה", "אומרים"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 17).take 4 = ["אמר", "ר'", "יוסי", "אבטולמוס"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 12).take 2 = ["ור\"ש", "אומרים"]) else
  false

theorem textualCase (d m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 6).take 4 = ["הרי", "זה", "חמר", "גמל"]) ∧
    (restricted d m = true ↔ d = true ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases m <;> decide

theorem consequence (d y : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 14).take 3 = ["ספק", "עירוב", "כשר"]) ∧
    (validEruv d y = false ↔ d = true ∧ y = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases y <;> decide

end Talmud.EiruvInDoubt
