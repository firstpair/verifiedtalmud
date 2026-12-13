import VerifiedTalmud.Catalog
/-! 115b:2. Represent the reported ordering by natural-number ranks. Raising the first rank by k preserves the strict ordering exactly when k is less than the original gap. No specific penalty is supplied. The comparison with burning does not by itself give a third distinct rank. An intermediate natural-number severity exists exactly if there is a gap of at least two. -/
namespace Talmud.IshmaelAndTheOrderOfTheOffenses
open Catalog

def words : List String := ["ת\"ר", "הברכות", "והקמיעין", "אע\"פ", "שיש", "בהן", "אותיות", "של", "שם", "ומעניינות", "הרבה", "שבתורה", "אין", "מצילין", "אותן", "מפני", "הדליקה", "אלא", "נשרפים", "במקומן", "[הן", "ואזכרותיהן]", "מכאן", "אמרו", "כותבי", "ברכות", "כשורפי", "תורה", "מעשה", "באחד", "שהיה", "כותב", "בצידן", "באו", "והודיעו", "את", "רבי", "ישמעאל", "והלך", "רבי", "ישמעאל", "לבודקו", "כשהיה", "עולה", "בסולם", "הרגיש", "בו", "נטל", "טומוס", "של", "ברכות", "ושקען", "בספל", "של", "מים", "ובלשון", "הזה", "אמר", "לו", "רבי", "ישמעאל", "גדול", "עונש", "האחרון", "מן", "הראשון"]

def severe (write sink : Nat) := write < sink

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 36).take 2 = ["רבי", "ישמעאל"]) else
  false

theorem textualCase (a b k : Nat) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 30).take 3 = ["שהיה", "כותב", "בצידן"] ∧
     (words.drop 51).take 4 = ["ושקען", "בספל", "של", "מים"] ∧
     (words.drop 61).take 5 = ["גדול", "עונש", "האחרון", "מן", "הראשון"]) ∧
    (severe (a+k) b ↔ k < b-a) := by
  refine ⟨by decide, ?_⟩
  unfold severe
  omega

theorem consequence (a b : Nat) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 24).take 4 = ["כותבי", "ברכות", "כשורפי", "תורה"] ∧
     (words.drop 61).take 5 = ["גדול", "עונש", "האחרון", "מן", "הראשון"]) ∧
    ((∃ c, severe a c ∧ severe c b) ↔ a+2 ≤ b) := by
  refine ⟨by decide, ?_⟩
  unfold severe; constructor
  · rintro ⟨c,h,k⟩; omega
  · intro h; exact ⟨a+1,by omega,by omega⟩

end Talmud.IshmaelAndTheOrderOfTheOffenses
