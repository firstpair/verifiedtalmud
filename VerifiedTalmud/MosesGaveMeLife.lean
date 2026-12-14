import VerifiedTalmud.Catalog
/-! 32a:31. The flags mark Moses pleading for Israel and God being pleased with his words; forgiveness follows the pair. Rav Yitzḥak, Rava’s source, is not linked because the name has several bearers. “You have given Me life with your words”: the pleading was welcome, so it led to pardon. -/
namespace Talmud.MosesGaveMeLife
open Catalog

def words : List String := ["(במדבר", "יד,", "כא)", "ואולם", "חי", "אני", "אמר", "רבא", "אמר", "רב", "יצחק", "מלמד", "שאמר", "לו", "הקדוש", "ב\"ה", "למשה", "משה", "החייתני", "בדבריך:"]

abbrev forgiven (mosesPleaded godPleased : Bool) : Bool := mosesPleaded && godPleased

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 6).take 3 = ["אמר", "רבא", "אמר"]) else
  if p = «moses» then decide ((words.drop 16).take 3 = ["למשה", "משה", "החייתני"]) else
  false

theorem textualCase (m g : Bool) :
    (inPassage «rava» = true ∧
     inPassage «moses» = true ∧
     (words.drop 3).take 3 = ["ואולם", "חי", "אני"]) ∧
    (forgiven m g = true ↔ m = true ∧ g = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases g <;> decide

theorem consequence (g : Bool) :
    (inPassage «rava» = true ∧
     inPassage «moses» = true ∧
     (words.drop 17).take 3 = ["משה", "החייתני", "בדבריך:"]) ∧
    (forgiven true g = g ∧ forgiven false g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.MosesGaveMeLife
