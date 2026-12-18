import VerifiedTalmud.Catalog
/-! 85b:1. Rabbi Asi, spelled רב אסי here, reports Rabbi Yohanan at 85a:18. The inference continues to 85b:1. The lien of a repaid loan is forgiven. The early date only gives the appearance of falsehood. The only reason the inference accepts is the forgiven lien. Assume nothing else about the document varies. -/
namespace Talmud.ReuseAfterRepaymentWrittenEarly
open Catalog

def words : List String := ["כשיקרא", "לא", "חיישינן"]

def context85ap18 : List String := ["דאמר", "רב", "אסי", "אמר", "ר'", "יוחנן", "שטר", "שלוה", "בו", "ופרעו", "אינו", "חוזר", "ולוה", "בו", "שכבר", "נמחל", "שיעבודו", "טעמא", "דנמחל", "שיעבודו", "אבל", "למיחזי"]
abbrev reusable2146 (forgiven _earlyDate : Bool) := !forgiven
def inPassage (p : Person) : Bool :=
  if p = «rabbi-assi» then decide ((context85ap18.drop 1).take 2 = ["רב", "אסי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context85ap18.drop 4).take 2 = ["ר'", "יוחנן"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 3 = ["כשיקרא", "לא", "חיישינן"]) ∧
    (reusable2146 f true = reusable2146 f false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f e : Bool) :
    (inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 3 = ["כשיקרא", "לא", "חיישינן"]) ∧
    (reusable2146 f e = false ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases e <;> decide

end Talmud.ReuseAfterRepaymentWrittenEarly
