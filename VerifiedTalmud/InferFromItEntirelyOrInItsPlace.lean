import VerifiedTalmud.Catalog
/-! 62b:1–2. All agree to infer from it entirely, and Rabbi’s reason is: just as there it is something given to the priest, so too here. The flag selects Rav Pappa’s reading; Ravina holds the opposite and is left unnamed since the catalog has two of him. Rav Pappa; anyone the model marks as giving that explanation is he. Rabbi is Rabbi Yehuda HaNasi. -/
namespace Talmud.InferFromItEntirelyOrInItsPlace
open Catalog

def paragraph1 : List String := ["רב", "פפא", "אמר", "דכולי", "עלמא", "דון", "מינה", "ומינה", "הוא", "והיינו", "טעמא", "דרבי", "כי", "התם", "מה", "התם", "דבר", "שמתנה", "לכהן", "אף", "הכא", "דבר", "שמתנה", "לכהן"]
def paragraph2 : List String := ["רבינא", "אמר", "דכולי", "עלמא", "דון", "מינה", "ואוקי", "באתרה", "והיינו", "טעמא", "דרבנן", "שלמיהם", "ריבויא", "הוא:"]

def words : List String := paragraph1 ++ paragraph2
abbrev giftToPriest (pappaReading : Bool) : Bool := pappaReading
abbrev explains (p : Person) : Bool := decide (p = «rav-pappa»)

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 0).take 3 = ["רב", "פפא", "אמר"]) else
  if p = «rabi» then decide ((words.drop 10).take 2 = ["טעמא", "דרבי"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 16).take 3 = ["דבר", "שמתנה", "לכהן"]) ∧
    (giftToPriest true = true ∧ giftToPriest false = false ∧ giftToPriest r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 0).take 5 = ["רב", "פפא", "אמר", "דכולי", "עלמא"]) ∧
    (∀ p : Person, explains p = true → p = «rav-pappa») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

end Talmud.InferFromItEntirelyOrInItsPlace
