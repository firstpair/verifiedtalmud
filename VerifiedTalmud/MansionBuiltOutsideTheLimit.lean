import VerifiedTalmud.Catalog
/-! 12a:4. The flags mark that gentile contractors built it and that they built it on Shabbat (as the English explains). They avoided the mansion only because of both. Two visitors stayed out; on the version that “he too did not enter”, Mar Zutra son of Rav Naḥman also stayed out, making three. -/
namespace Talmud.MansionBuiltOutsideTheLimit
open Catalog

def words : List String := ["מר", "זוטרא", "בריה", "דרב", "נחמן", "בנו", "ליה", "אפדנא", "מקבלי", "קיבולת", "חוץ", "לתחום", "איקלע", "רב", "ספרא", "ורב", "הונא", "בר", "חיננא", "ולא", "עלו", "לגביה", "ואיכא", "דאמרי", "הוא", "נמי", "לא", "על", "בגוויה"]

abbrev avoided (builtOnShabbat byContractors : Bool) : Bool := builtOnShabbat && byContractors
abbrev abstainers (visitors : Nat) (ownerToo : Bool) : Nat := visitors + (if ownerToo then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «mar-zutra-b-rav-nachman» then decide ((words.drop 0).take 5 = ["מר", "זוטרא", "בריה", "דרב", "נחמן"]) else
  if p = «rav-safra» then decide ((words.drop 13).take 2 = ["רב", "ספרא"]) else
  if p = «rav-huna-b-chinana» then decide ((words.drop 15).take 4 = ["ורב", "הונא", "בר", "חיננא"]) else
  false

theorem textualCase (s c : Bool) :
    (inPassage «mar-zutra-b-rav-nachman» = true ∧
     inPassage «rav-safra» = true ∧
     inPassage «rav-huna-b-chinana» = true ∧
     (words.drop 19).take 3 = ["ולא", "עלו", "לגביה"]) ∧
    (avoided s c = true ↔ s = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases c <;> decide

theorem consequence (o : Bool) :
    (inPassage «mar-zutra-b-rav-nachman» = true ∧
     inPassage «rav-safra» = true ∧
     inPassage «rav-huna-b-chinana» = true ∧
     (words.drop 24).take 5 = ["הוא", "נמי", "לא", "על", "בגוויה"]) ∧
    (abstainers 2 o = 3 ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.MansionBuiltOutsideTheLimit
