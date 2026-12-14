import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 36b:2–3. Count bread, oil, wine and daughters as one each. Each flag marks a decree made on account of idolatry. Geniva says this of all four, in the name of Rav. -/
namespace Talmud.DecreesChainedToIdolatry
open Catalog

def paragraph2 : List String := ["גופא", "אמר", "באלי", "אמר", "אבימי", "נותאה", "משמיה", "דרב", "פיתן", "ושמנן", "יינן", "ובנותיהן", "כולן", "משמונה", "עשר", "דבר", "הן", "בנותיהן", "מאי", "היא", "אמר", "רב", "נחמן", "בר", "יצחק", "גזרו", "על", "בנותיהן", "נידות", "מעריסותן"]
def paragraph3 : List String := ["וגניבא", "משמיה", "דרב", "אמר", "כולן", "משום", "עבודת", "כוכבים", "גזרו", "בהן", "דכי", "אתא", "רב", "אחא", "בר", "אדא", "א\"ר", "יצחק", "גזרו", "על", "פיתן", "משום", "שמנן", "מאי", "אולמיה", "דשמן", "מפת"]

def words : List String := paragraph2 ++ paragraph3
abbrev genivaReason (bread oil wine daughters : Bool) := bread && oil && wine && daughters

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 6).take 3 = ["משמיה", "דרב", "פיתן"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 22).take 3 = ["נחמן", "בר", "יצחק"]) else
  if p = «geniva» then decide ((words.drop 30).take 2 = ["וגניבא", "משמיה"]) else
  if p = «rav-aha-b-adda» then decide ((words.drop 43).take 3 = ["אחא", "בר", "אדא"]) else
  false

theorem textualCase (a b c d : Nat) :
    (inPassage «rav» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «geniva» = true ∧
     inPassage «rav-aha-b-adda» = true ∧
     (words.drop 8).take 4 = ["פיתן", "ושמנן", "יינן", "ובנותיהן"]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → a + b + c + d = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b c d : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «geniva» = true ∧
     inPassage «rav-aha-b-adda» = true ∧
     (words.drop 34).take 6 = ["כולן", "משום", "עבודת", "כוכבים", "גזרו", "בהן"]) ∧
    (genivaReason a b c d = true ↔ a = true ∧ b = true ∧ c = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

end Talmud.DecreesChainedToIdolatry
