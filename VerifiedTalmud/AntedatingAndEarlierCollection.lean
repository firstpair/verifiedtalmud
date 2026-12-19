import VerifiedTalmud.Catalog
/-! 72a:7. Compare dates as ordered days with the stated lien effective on its date. A later date opens no spurious interval before the debt existed. Reish Lakish associates the text with Rabbi Meir. Rabbi Yoḥanan’s alternative invokes risk of collection from the stated date. An intervening sale is possible precisely for antedating. -/
namespace Talmud.AntedatingAndEarlierCollection
open Catalog

def words : List String := ["תנן", "התם", "שטרי", "חוב", "המוקדמין", "פסולין", "והמאוחרין", "כשרין", "מוקדמין", "אמאי", "פסולין", "נהי", "דלא", "גבו", "מזמן", "ראשון", "ניגבו", "מזמן", "שני"]

def context72ap8 : List String := ["אמר", "ר'", "שמעון", "בן", "לקיש", "במחלוקת", "שנויה", "ור\"מ", "היא", "ורבי", "יוחנן", "אמר", "אפי'", "תימא", "רבנן", "גזירה", "שמא", "יגבה", "מזמן", "ראשון"]
def premature (stated actual sold : Nat) := stated ≤ sold ∧ sold < actual
def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((context72ap8.drop 1).take 4 = ["ר'", "שמעון", "בן", "לקיש"]) else
  if p = «rabbi-meir» then decide ((context72ap8.drop 7).take 2 = ["ור\"מ", "היא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context72ap8.drop 9).take 3 = ["ורבי", "יוחנן", "אמר"]) else
  false

theorem textualCase (stated actual sale : Nat) (h : actual ≤ stated) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 2).take 6 = ["שטרי", "חוב", "המוקדמין", "פסולין", "והמאוחרין", "כשרין"]) ∧
    (((context72ap8.drop 15).take 5 = ["גזירה", "שמא", "יגבה", "מזמן", "ראשון"]) ∧ (¬ premature stated actual sale)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold premature
  omega

theorem consequence (stated actual : Nat) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 11).take 8 = ["נהי", "דלא", "גבו", "מזמן", "ראשון", "ניגבו", "מזמן", "שני"]) ∧
    (((context72ap8.drop 15).take 5 = ["גזירה", "שמא", "יגבה", "מזמן", "ראשון"]) ∧ ((∃ sale, premature stated actual sale) ↔ stated < actual)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  constructor
  · rintro ⟨s, h⟩
    unfold premature at h
    omega
  · intro h
    exact ⟨stated, Nat.le_refl _, h⟩

end Talmud.AntedatingAndEarlierCollection
