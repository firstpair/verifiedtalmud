import VerifiedTalmud.Catalog
/-! 3b:1–2. The flags mark that it is of its mother’s species and that it has some of her features. A goat-like offspring of a ewe is exempt unless it has some of the ewe’s features. The flags mark a gentile’s share in the animal and the slight blemish its removal would cause. Even then the animal is exempt, as Rav Huna holds, against Rav Ḥisda and Rava. -/
namespace Talmud.ExemptEvenForASlightBlemish
open Catalog

def paragraph1 : List String := ["הכי", "אמר", "רבי", "יוחנן", "אפי'", "מום", "קל", "והדתנן", "רחל", "שילדה", "מין", "עז", "ועז", "שילדה", "מין", "רחל", "פטורה", "מן", "הבכורה", "ואם", "יש", "בו", "מקצת", "סימנין", "חייב", "מום", "קבוע", "הוי", "לשחוט", "עליו"]
def paragraph2 : List String := ["בשלמא", "מום", "קל", "קא", "משמע", "לן", "כדרב", "הונא", "ולאפוקי", "מדרב", "חסדא", "ורבא"]

def words : List String := paragraph1 ++ paragraph2
abbrev obligated (sameSpecies someMarks : Bool) : Bool := sameSpecies || someMarks
abbrev exempt (gentileShare slightBlemish : Bool) : Bool := gentileShare

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 2 = ["רבי", "יוחנן"]) else
  if p = «rav-huna» then decide ((words.drop 36).take 2 = ["כדרב", "הונא"]) else
  if p = «rav-chisda» then decide ((words.drop 39).take 2 = ["מדרב", "חסדא"]) else
  if p = «rava» then decide ((words.drop 41).take 1 = ["ורבא"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rava» = true ∧
     (words.drop 19).take 6 = ["ואם", "יש", "בו", "מקצת", "סימנין", "חייב"]) ∧
    (obligated false m = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rava» = true ∧
     (words.drop 30).take 8 = ["בשלמא", "מום", "קל", "קא", "משמע", "לן", "כדרב", "הונא"]) ∧
    (exempt true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ExemptEvenForASlightBlemish
