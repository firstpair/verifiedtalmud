import VerifiedTalmud.Catalog
/-! 10a:9–10. The post is discernible from outside even though it appears flush from inside. The predicate records support for this particular case. The response relies on Ḥiyya’s explicit teaching. The test isolates availability of this answer while keeping the earlier challenge fixed. -/
namespace Talmud.TheOutsideViewAndChiyyasTeaching
open Catalog

def paragraph9 : List String := ["והלכתא", "נראה", "מבחוץ", "ושוה", "מבפנים", "נידון", "משום", "לחי", "תיובתא", "והלכתא"]
def paragraph10 : List String := ["אין", "משום", "דתני", "רבי", "חייא", "כוותיה:"]

def words : List String := paragraph9 ++ paragraph10
abbrev support (visibleOutside flushInside explicitReport : Bool) := visibleOutside && flushInside && explicitReport

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((words.drop 13).take 2 = ["רבי", "חייא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 1).take 7 = ["נראה", "מבחוץ", "ושוה", "מבפנים", "נידון", "משום", "לחי"]) ∧
    (support true true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 8).take 2 = ["תיובתא", "והלכתא"] ∧
     (words.drop 10).take 6 = ["אין", "משום", "דתני", "רבי", "חייא", "כוותיה:"]) ∧
    (support true true r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.TheOutsideViewAndChiyyasTeaching
