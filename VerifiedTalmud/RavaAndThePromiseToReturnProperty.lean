import VerifiedTalmud.Catalog
/-! 65b:10–11. In Rava’s reading a seller’s condition differs from the buyer’s voluntary undertaking. If every undertaking is honored, the modeled return can be identical for every funding outcome while the two rulings differ. Even observing both the presence of funds and the actual return cannot reconstruct which initial terms were used. -/
namespace Talmud.RavaAndThePromiseToReturnProperty
open Catalog

def paragraph10 : List String := ["מכר", "לו", "בית", "מכר", "לו", "שדה", "ואמר", "לו", "לכשיהיו", "לי", "מעות", "החזירם", "לי", "אסור", "לכשיהיו", "לך", "מעות", "אחזירם", "לך", "מותר:", "מאן", "תנא", "אמר", "רב", "הונא", "בריה", "דרב", "יהושע", "דלא", "כרבי", "יהודה", "דאי", "רבי", "יהודה", "האמר", "צד", "אחד", "בריבית", "מותר"]
def paragraph11 : List String := ["מאי", "שנא", "רישא", "ומ\"ש", "סיפא", "אמר", "רבא", "רישא", "דלא", "אמר", "ליה", "מדעתיה", "סיפא", "דא\"ל", "מדעתיה:"]

def words : List String := paragraph10 ++ paragraph11
inductive Offer where
 | sellerCondition | buyerVoluntary
 deriving DecidableEq
def allowed (o : Offer) := o == .buyerVoluntary
def outcome (o : Offer) (funds : Bool) := match o with
 | .sellerCondition | .buyerVoluntary => funds

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 23).take 5 = ["רב", "הונא", "בריה", "דרב", "יהושע"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 29).take 2 = ["כרבי", "יהודה"]) else
  if p = «rava» then decide ((words.drop 45).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rava» = true ∧
     (words.drop 8).take 6 = ["לכשיהיו", "לי", "מעות", "החזירם", "לי", "אסור"] ∧
     (words.drop 14).take 6 = ["לכשיהיו", "לך", "מעות", "אחזירם", "לך", "מותר:"] ∧
     (words.drop 51).take 3 = ["סיפא", "דא\"ל", "מדעתיה:"]) ∧
    ((∀ b, outcome .sellerCondition b = outcome .buyerVoluntary b) ∧ allowed .sellerCondition ≠ allowed .buyerVoluntary) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rava» = true ∧
     (words.drop 46).take 5 = ["רישא", "דלא", "אמר", "ליה", "מדעתיה"] ∧
     (words.drop 51).take 3 = ["סיפא", "דא\"ל", "מדעתיה:"]) ∧
    (¬ ∃ f : Bool → Bool → Bool, ∀ o b, f b (outcome o b) = allowed o) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨f,h⟩; have k := (h .sellerCondition true).symm.trans (h .buyerVoluntary true); contradiction

end Talmud.RavaAndThePromiseToReturnProperty
