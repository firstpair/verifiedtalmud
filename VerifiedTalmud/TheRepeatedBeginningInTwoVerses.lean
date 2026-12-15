import VerifiedTalmud.Catalog
/-! 20a:6. Compare the cited fragments from Deuteronomy and Joshua, retaining their different continuations. Assume the analogy transfers each miracle reported for Joshua to Moses as in the aligned explanation. No converse is assumed. -/
namespace Talmud.TheRepeatedBeginningInTwoVerses
open Catalog

def words : List String := ["אמר", "רבי", "אלעזר", "אתיא", "אחל", "אחל", "כתיב", "הכא", "(דברים", "ב,", "כה)", "אחל", "תת", "פחדך", "וכתיב", "התם", "(יהושע", "ג,", "ז)", "אחל", "גדלך"]

abbrev sharedStart (a b : List String) := a.head? = b.head?

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 1).take 2 = ["רבי", "אלעזר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 3).take 3 = ["אתיא", "אחל", "אחל"] ∧
     (words.drop 11).take 3 = ["אחל", "תת", "פחדך"]) ∧
    (sharedStart ["אחל","תת","פחדך"] ["אחל","גדלך"] ∧ ["אחל","תת","פחדך"] ≠ ["אחל","גדלך"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (joshua moses : Nat → Prop) (event : Nat) (transfer : ∀ e, joshua e → moses e) (h : joshua event) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 19).take 2 = ["אחל", "גדלך"]) ∧
    (moses event) := by
  refine ⟨by decide, ?_⟩
  exact transfer event h

end Talmud.TheRepeatedBeginningInTwoVerses
