import VerifiedTalmud.Catalog
/-! 82a:4–5. The flags mark material that fire consumes and moist material. The harm to the teeth is from dry grasses; moist ones do no harm. The disputants of the paragraph are Rav Ḥisda and Rav Hamnuna, who is left unnamed since the catalog has two of that name. Rav Ḥisda and Ravina disagree; the baraita supports the view that an odor of filth dominates him. The flags mark the need and its relief. -/
namespace Talmud.WipingWithMoistOrDryOnShabbat
open Catalog

def paragraph4 : List String := ["היו", "לפניו", "צרור", "ועשבים", "רב", "חסדא", "ורב", "המנונא", "חד", "אמר", "מקנח", "בצרור", "ואין", "מקנח", "בעשבים", "וחד", "אמר", "מקנח", "בעשבים", "ואין", "מקנח", "בצרור", "מיתיבי", "המקנח", "בדבר", "שהאור", "שולטת", "בו", "שיניו", "התחתונות", "נושרות", "לא", "קשיא", "הא", "בלחין", "הא", "ביבשין"]
def paragraph5 : List String := ["הנצרך", "לפנות", "ואינו", "נפנה", "רב", "חסדא", "ורבינא", "חד", "אמר", "רוח", "רעה", "שולטת", "בו", "וחד", "אמר", "רוח", "זוהמא", "שולטת", "בו", "תניא", "כמאן", "דאמר", "רוח", "זוהמא", "שולטת", "בו", "דתניא", "הנצרך", "לנקביו", "ואוכל", "דומה", "לתנור", "שהסיקוהו", "על", "גב", "אפרו", "וזו", "היא", "תחלת", "רוח", "זוהמא"]

def words : List String := paragraph4 ++ paragraph5
abbrev harmful (fireConsumes moist : Bool) : Bool := fireConsumes && !moist
abbrev odorRules (needsToRelieve relieved : Bool) : Bool := needsToRelieve && !relieved

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 41).take 3 = ["רב", "חסדא", "ורבינא"]) else
  if p = «ravina-(i)» then decide ((words.drop 43).take 1 = ["ורבינא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 31).take 6 = ["לא", "קשיא", "הא", "בלחין", "הא", "ביבשין"]) ∧
    (harmful f true = false ∧ harmful true false = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (r : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 73).take 5 = ["וזו", "היא", "תחלת", "רוח", "זוהמא"]) ∧
    (odorRules true r = !r ∧ odorRules false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.WipingWithMoistOrDryOnShabbat
