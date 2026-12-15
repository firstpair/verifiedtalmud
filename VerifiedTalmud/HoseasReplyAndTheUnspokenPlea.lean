import VerifiedTalmud.Catalog
/-! 87a:13. Attach the named ancestors to the proposed appeal for mercy, preserving their order. Distinguish the narrated request for replacement from the counterfactual plea. -/
namespace Talmud.HoseasReplyAndTheUnspokenPlea
open Catalog

def words : List String := ["אמר", "לו", "הקדוש", "ברוך", "הוא", "להושע", "בניך", "חטאו", "והיה", "לו", "לומר", "בניך", "הם", "בני", "חנוניך", "הם", "בני", "אברהם", "יצחק", "ויעקב", "גלגל", "רחמיך", "עליהן", "לא", "דיו", "שלא", "אמר", "כך", "אלא", "אמר", "לפניו", "רבש\"ע", "כל", "העולם", "שלך", "הוא", "העבירם", "באומה", "אחרת"]

inductive Reply where | mercy | exchange deriving DecidableEq
abbrev forebears := [«abraham», «isaac», «jacob»]
abbrev appeal (reply : Reply) := if reply = .mercy then forebears else []

def inPassage (p : Person) : Bool :=
  if p = «hoshea-(the-prophet)» then decide ((words.drop 5).take 1 = ["להושע"]) else
  if p = «abraham» then decide ((words.drop 17).take 1 = ["אברהם"]) else
  if p = «isaac» then decide ((words.drop 18).take 1 = ["יצחק"]) else
  if p = «jacob» then decide ((words.drop 19).take 1 = ["ויעקב"]) else
  false

theorem textualCase  :
    (inPassage «hoshea-(the-prophet)» = true ∧
     inPassage «abraham» = true ∧
     inPassage «isaac» = true ∧
     inPassage «jacob» = true ∧
     (words.drop 8).take 3 = ["והיה", "לו", "לומר"] ∧
     (words.drop 16).take 7 = ["בני", "אברהם", "יצחק", "ויעקב", "גלגל", "רחמיך", "עליהן"]) ∧
    (appeal .mercy = [«abraham», «isaac», «jacob»] ∧ forebears.Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «hoshea-(the-prophet)» = true ∧
     inPassage «abraham» = true ∧
     inPassage «isaac» = true ∧
     inPassage «jacob» = true ∧
     (words.drop 23).take 5 = ["לא", "דיו", "שלא", "אמר", "כך"] ∧
     (words.drop 36).take 3 = ["העבירם", "באומה", "אחרת"]) ∧
    (appeal .exchange = [] ∧ appeal .exchange ≠ appeal .mercy) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HoseasReplyAndTheUnspokenPlea
