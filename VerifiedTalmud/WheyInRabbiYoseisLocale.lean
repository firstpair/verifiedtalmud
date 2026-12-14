import VerifiedTalmud.Catalog
/-! 52b:2–3. The first flag says the vow was made in Rabbi Yosei’s locale; the second that he vowed off milk. There whey is called “whey of milk”, so the vow covers it. The baraita follows the Rabbis’ locale, where milk and whey have separate names, and permits whey. -/
namespace Talmud.WheyInRabbiYoseisLocale
open Catalog

def paragraph2 : List String := ["לא", "קשיא", "מר", "כי", "אתריה", "ומר", "כי", "אתריה", "באתרא", "דרבנן", "קרו", "לחלבא", "חלבא", "ולקומא", "קומא", "באתריה", "דרבי", "יוסי", "לקומא", "נמי", "קרו", "ליה", "קומא", "דחלבא"]
def paragraph3 : List String := ["תניא", "הנודר", "מן", "החלב", "מותר", "בקום", "מן", "הקום", "מותר", "בחלב", "מן", "החלב", "מותר", "בגבינה", "מן", "הגבינה", "מותר", "בחלב", "מן", "הרוטב", "מותר", "בקיפה", "מן", "הקיפה", "מותר", "ברוטב", "אם", "אמר", "בשר", "זה", "עלי", "אסור", "בו", "וברוטבו", "ובקיפו"]

def words : List String := paragraph2 ++ paragraph3
abbrev wheyForbidden (yoseLocale vowedFromMilk : Bool) : Bool := yoseLocale && vowedFromMilk

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 16).take 3 = ["דרבי", "יוסי", "לקומא"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 15).take 9 = ["באתריה", "דרבי", "יוסי", "לקומא", "נמי", "קרו", "ליה", "קומא", "דחלבא"]) ∧
    (wheyForbidden true true = true ∧ wheyForbidden y false = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (v : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 25).take 5 = ["הנודר", "מן", "החלב", "מותר", "בקום"]) ∧
    (wheyForbidden false v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.WheyInRabbiYoseisLocale
