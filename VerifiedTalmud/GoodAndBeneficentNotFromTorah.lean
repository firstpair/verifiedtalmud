import VerifiedTalmud.Catalog
/-! 46a:14. It opens with “Blessed” but does not close with it, unlike a Torah-level blessing of the grace after meals. The first flag marks opening with “Blessed”, the second closing with it; most blessings do both. -/
namespace Talmud.GoodAndBeneficentNotFromTorah
open Catalog

def words : List String := ["אמר", "רב", "יצחק", "בר", "שמואל", "בר", "מרתא", "משמיה", "דרב", "תדע", "דהטוב", "והמטיב", "לאו", "דאורייתא", "שהרי", "פותח", "בה", "בברוך", "ואין", "חותם", "בה", "בברוך", "כדתניא", "כל", "הברכות", "כולן", "פותח", "בהן", "בברוך", "וחותם", "בהן", "בברוך", "חוץ", "מברכת", "הפירות", "וברכת", "המצות", "וברכה", "הסמוכה", "לחברתה", "וברכה", "אחרונה", "שבקריאת", "שמע", "יש", "מהן", "שפותח", "בהן", "בברוך", "ואין", "חותם", "בברוך"]

abbrev opensAndCloses (opens closes : Bool) := opens && closes

def inPassage (p : Person) : Bool :=
  if p = «rav-yitzhak-b-shmuel-b-marta» then decide ((words.drop 1).take 6 = ["רב", "יצחק", "בר", "שמואל", "בר", "מרתא"]) else
  if p = «rav» then decide ((words.drop 7).take 2 = ["משמיה", "דרב"]) else
  false

theorem textualCase  :
    (inPassage «rav-yitzhak-b-shmuel-b-marta» = true ∧
     inPassage «rav» = true ∧
     (words.drop 14).take 8 = ["שהרי", "פותח", "בה", "בברוך", "ואין", "חותם", "בה", "בברוך"]) ∧
    (opensAndCloses true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    (inPassage «rav-yitzhak-b-shmuel-b-marta» = true ∧
     inPassage «rav» = true ∧
     (words.drop 23).take 9 = ["כל", "הברכות", "כולן", "פותח", "בהן", "בברוך", "וחותם", "בהן", "בברוך"]) ∧
    (opensAndCloses true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.GoodAndBeneficentNotFromTorah
