import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 126b:2–3. The flags mark the firstborn and that he waived part of his portion. The ruling is that he has his double share even before division. Since he waived part, he waived the whole estate and takes only a single share. -/
namespace Talmud.FirstbornWhoWaivedPart
open Catalog

def paragraph2 : List String := ["שלחו", "מתם", "בכור", "שמכר", "קודם", "חלוקה", "לא", "עשה", "כלום", "אלמא", "אין", "לו", "לבכור", "קודם", "חלוקה", "והלכתא", "יש", "לבכור", "קודם", "חלוקה"]
def paragraph3 : List String := ["מר", "זוטרא", "מדרישבא", "פלג", "בצנא", "דפלפלי", "בהדי", "אחין", "בשוה", "אתא", "לקמיה", "דרב", "אשי", "אמר", "ליה", "הואיל", "ויתרתה", "במקצת", "ויתרתה", "בכל", "הנכסים", "כולן:"]

def words : List String := paragraph2 ++ paragraph3
abbrev share (firstborn waivedSome : Bool) : Nat := if firstborn && !waivedSome then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «mar-zutra-of-darishba» then decide ((words.drop 20).take 3 = ["מר", "זוטרא", "מדרישבא"]) else
  if p = «rav-ashi» then decide ((words.drop 31).take 2 = ["דרב", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «mar-zutra-of-darishba» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 15).take 5 = ["והלכתא", "יש", "לבכור", "קודם", "חלוקה"]) ∧
    (share true false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Bool) :
    (inPassage «mar-zutra-of-darishba» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 35).take 6 = ["הואיל", "ויתרתה", "במקצת", "ויתרתה", "בכל", "הנכסים"]) ∧
    (share true true = 1 ∧ share false w = 1) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.FirstbornWhoWaivedPart
