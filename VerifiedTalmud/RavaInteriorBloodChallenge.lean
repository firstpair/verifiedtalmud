import VerifiedTalmud.Catalog
/-! 10b:33–34. At this point the Gemara grants Rabbi Eliezer’s explanation and seeks the reason for the Sages. In Rava’s proposed inference from a burnt offering, taking the guilt offering’s blood inside cannot by itself invalidate it. This side ends before his comparison is complete. -/
namespace Talmud.RavaInteriorBloodChallenge
open Catalog

def paragraph33 : List String := ["בשלמא", "רבי", "אליעזר", "כדקאמר", "טעמא", "אלא", "רבנן", "מאי", "טעמא"]
def paragraph34 : List String := ["אמר", "רבא", "אשם", "נכנס", "דמו", "לפנים", "פסול", "לא", "מצית", "אמרת", "קל", "וחומר", "מעולה", "מה"]

def words : List String := paragraph33 ++ paragraph34
inductive Side where
  | eliezer | sages
def needsReason : Side → Bool
  | .eliezer => false
  | .sages => true
def invalidatedByEntry (wouldInvalidate : Bool) (bloodEntered : Bool) :=
   wouldInvalidate && bloodEntered

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 1).take 2 = ["רבי", "אליעזר"]) else
  if p = «rava» then decide ((words.drop 9).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (s : Side) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rava» = true ∧
     (words.drop 0).take 9 = ["בשלמא", "רבי", "אליעזר", "כדקאמר", "טעמא", "אלא", "רבנן", "מאי", "טעמא"]) ∧
    (needsReason s = true ↔ s = .sages) := by
  refine ⟨by decide, ?_⟩
  cases s <;> simp [needsReason]

theorem consequence (inside : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rava» = true ∧
     (words.drop 11).take 11 = ["אשם", "נכנס", "דמו", "לפנים", "פסול", "לא", "מצית", "אמרת", "קל", "וחומר", "מעולה"]) ∧
    (invalidatedByEntry false inside = false) := by
  refine ⟨by decide, ?_⟩
  cases inside <;> decide

end Talmud.RavaInteriorBloodChallenge
