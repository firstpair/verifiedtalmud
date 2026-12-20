import VerifiedTalmud.Catalog
/-! 16a:14. Count weddings in the claimed class. If all generate reports, that class has no unpublicized member to which the proposed witnesses could be referring. The next page challenges exactly that premise. Use an illustrative population. Of sixty marriages in the first class, fifty generate reports. Forty in the widow class generate none. Both majorities in the argument hold and the quiet subset still contains ten from the first class, now outnumbered. These numbers assert no historical frequencies. -/
namespace Talmud.TheMissingWeddingReport
open Catalog

def words : List String := ["וכיון", "דרוב", "נשים", "בתולות", "נישאות", "כי", "לא", "אתו", "עדים", "מאי", "הוי", "אמר", "רבינא", "משום", "דאיכא", "למימר", "רוב", "נשים", "בתולות", "נישאות", "ומיעוט", "אלמנות", "וכל", "הנשאת", "בתולה", "יש", "לה", "קול"]
def context16bp1 : List String := ["וזו", "הואיל", "ואין", "לה", "קול", "איתרע", "לה", "רובא"]
def context16bp2 : List String := ["אי", "כל", "הנשאת", "בתולה", "יש", "לה", "קול", "כי", "אתו", "עדים", "מאי", "הוי", "הנך", "סהדי", "שקרי", "נינהו", "אלא", "אמר", "רבינא", "רוב", "הנשאת", "בתולה", "יש", "לה", "קול", "וזו", "הואיל", "ואין", "לה", "קול", "איתרע", "לה", "רובא:"]


def quiet (total publicized : Nat) := total - publicized

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 11).take 2 = ["אמר", "רבינא"]) else
  false

theorem universal (p t : Nat) :
    (inPassage «ravina-(i)» = true ∧
     (context16bp2.drop 12).take 4 = ["הנך", "סהדי", "שקרי", "נינהו"] ∧
     (words.drop 22).take 6 = ["וכל", "הנשאת", "בתולה", "יש", "לה", "קול"]) ∧
    (p ≤ t → (quiet t p = 0 ↔ p = t)) := by
  refine ⟨by decide, ?_⟩
  unfold quiet
  omega

theorem reversal :
    (inPassage «ravina-(i)» = true ∧
     (context16bp1.drop 0).take 8 = ["וזו", "הואיל", "ואין", "לה", "קול", "איתרע", "לה", "רובא"] ∧
     (context16bp2.drop 19).take 6 = ["רוב", "הנשאת", "בתולה", "יש", "לה", "קול"] ∧
     (words.drop 16).take 6 = ["רוב", "נשים", "בתולות", "נישאות", "ומיעוט", "אלמנות"]) ∧
    (60 > 40 ∧ 50 > quiet 60 50 ∧ 0 < quiet 60 50 ∧ quiet 60 50 < quiet 40 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheMissingWeddingReport
