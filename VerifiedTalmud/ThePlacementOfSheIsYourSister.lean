import VerifiedTalmud.Catalog
/-! 22b:15–17. Model the Rabbis’ argument. Explicit repetition alone could coexist with deriving warnings by inference. The additional marker rules out this explanation. Rabbi Yosei son of Rabbi Yehuda tests placement. A rule sensitive only to presence cannot distinguish two locations. -/
namespace Talmud.ThePlacementOfSheIsYourSister
open Catalog

def paragraph15 : List String := ["ורבנן", "אף", "על", "גב", "דכתיב", "אחותך", "איצטריך", "למכתב", "היא", "שלא", "תאמר", "בעלמא", "מזהירין", "מן", "הדין"]
def paragraph16 : List String := ["וכ\"ת", "אחותך", "דכתב", "רחמנא", "למה", "לי", "מילתא", "דאתיא", "בק\"ו", "טרח", "וכתב", "לה", "קרא", "כתב", "רחמנא", "היא"]
def paragraph17 : List String := ["ורבי", "יוסי", "בר'", "יהודה", "אם", "כן", "ליכתביה", "רחמנא", "לאחותך", "היא", "באידך", "קרא"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
abbrev unrestricted (extraMarker : Bool) := !extraMarker

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 31).take 4 = ["ורבי", "יוסי", "בר'", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 5).take 4 = ["אחותך", "איצטריך", "למכתב", "היא"] ∧
     (words.drop 21).take 7 = ["מילתא", "דאתיא", "בק\"ו", "טרח", "וכתב", "לה", "קרא"]) ∧
    (unrestricted false = true ∧ unrestricted true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 35).take 8 = ["אם", "כן", "ליכתביה", "רחמנא", "לאחותך", "היא", "באידך", "קרא"]) ∧
    (¬ ∃ rule : Bool → Prop, rule (true || false) ∧ ¬ rule (false || true)) := by
  refine ⟨by decide, ?_⟩
  intro h; obtain ⟨rule, here, there⟩ := h; exact there here

end Talmud.ThePlacementOfSheIsYourSister
