import VerifiedTalmud.Catalog
/-! 124a:1–3. For integral handbreadths, with removal limited to the existing width, the first qualifying removal leaves exactly three when the original width is at least four. The proposed requirement about scraping is separate from the calculation. Two successive reductions cross the size threshold precisely when their sum would. -/
namespace Talmud.MeirAndTheFourHandbreadthLimit
open Catalog

def paragraph1 : List String := ["עד", "שיהא", "בארץ", "רבי", "מאיר", "אומר", "אינו", "צריך", "לא", "לגרור", "את", "הטפילה", "ולא", "עד", "שיהא", "בארץ", "אלא", "ממעטו", "מבפנים", "מארבע", "טפחים"]
def paragraph2 : List String := ["כי", "ממעט", "לה", "מד'", "מיהא", "טהור", "אמאי", "לימא", "הא", "חלים", "וקאי"]
def paragraph3 : List String := ["אמר", "ליה", "רבא", "ואימא", "מדרבנן", "גורר", "את", "הטפילה", "עד", "שיהא", "בארץ"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev below (width removed : Nat) := width - removed < 4

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 3).take 2 = ["רבי", "מאיר"]) else
  if p = «rava» then decide ((words.drop 34).take 1 = ["רבא"]) else
  false

theorem textualCase (w r : Nat) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rava» = true ∧
     (words.drop 17).take 4 = ["ממעטו", "מבפנים", "מארבע", "טפחים"] ∧
     (words.drop 21).take 3 = ["כי", "ממעט", "לה"] ∧
     (words.drop 25).take 2 = ["מיהא", "טהור"]) ∧
    (4 ≤ w → r ≤ w → (below w r ∧ ¬ below w (r-1) ↔ w = r + 3)) := by
  refine ⟨by decide, ?_⟩
  unfold below
  omega

theorem consequence (w a b : Nat) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rava» = true ∧
     (words.drop 6).take 6 = ["אינו", "צריך", "לא", "לגרור", "את", "הטפילה"] ∧
     (words.drop 35).take 5 = ["ואימא", "מדרבנן", "גורר", "את", "הטפילה"]) ∧
    (below (w-a) b ↔ w < a+b+4) := by
  refine ⟨by decide, ?_⟩
  unfold below
  omega

end Talmud.MeirAndTheFourHandbreadthLimit
