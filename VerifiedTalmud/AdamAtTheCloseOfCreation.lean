import VerifiedTalmud.Catalog
/-! 38a:13. Index the gnat’s earlier place by n and Adam’s by the next position in this selected sequence. The order supplies the response to pride. With Adam’s creation on the eve of Shabbat, the next stage in the sequence is the Sabbath obligation. There is no intervening position. -/
namespace Talmud.AdamAtTheCloseOfCreation
open Catalog

def words : List String := ["ת\"ר", "אדם", "נברא", "בערב", "שבת", "ומפני", "מה", "שלא", "יהו", "המינים", "אומרים", "שותף", "היה", "לו", "להקדוש", "ברוך", "הוא", "במעשה", "בראשית", "דבר", "אחר", "שאם", "תזוח", "דעתו", "עליו", "אומר", "לו", "יתוש", "קדמך", "במעשה", "בראשית", "דבר", "אחר", "כדי", "שיכנס", "למצוה", "מיד"]

abbrev created (earlier : Nat) := earlier + 1
abbrev sabbath (earlier : Nat) := created earlier + 1

def inPassage (p : Person) : Bool :=
  if p = «adam» then decide ((words.drop 1).take 1 = ["אדם"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «adam» = true ∧
     (words.drop 1).take 4 = ["אדם", "נברא", "בערב", "שבת"] ∧
     (words.drop 27).take 4 = ["יתוש", "קדמך", "במעשה", "בראשית"]) ∧
    (n < created n) := by
  refine ⟨by decide, ?_⟩
  unfold created; omega

theorem consequence (n k : Nat) :
    (inPassage «adam» = true ∧
     (words.drop 33).take 4 = ["כדי", "שיכנס", "למצוה", "מיד"]) ∧
    (¬ (created n < k ∧ k < sabbath n)) := by
  refine ⟨by decide, ?_⟩
  unfold sabbath; omega

end Talmud.AdamAtTheCloseOfCreation
