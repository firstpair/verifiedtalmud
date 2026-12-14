import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 39b:11–12. The flag marks spittle visible to the court on the ground. He ends it with the clause that the court had them read what is written in the Torah of Moses. -/
namespace Talmud.SpittleSeenAndRecital
open Catalog

def paragraph11 : List String := ["ואיטלע", "לה", "רגלא", "דימינא", "ושרת", "סיניה", "מעל", "רגלוהי", "וירקת", "באנפוהי", "רוקא", "דמתחזיא", "לבי", "דינא", "על", "ארעא"]
def paragraph12 : List String := ["ורבי", "חייא", "בר", "אויא", "מסיים", "בה", "משמיה", "דרב", "יהודה", "ואקרינהו", "מה", "דכתיב", "בספר", "אורייתא", "דמשה"]

def words : List String := paragraph11 ++ paragraph12
abbrev valid (seenByCourt : Bool) := seenByCourt
abbrev complete (recitalClause : Bool) := recitalClause

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hiyya-b-rav-avya» then decide ((words.drop 17).take 3 = ["חייא", "בר", "אויא"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 22).take 3 = ["משמיה", "דרב", "יהודה"]) else
  if p = «moses» then decide ((words.drop 30).take 1 = ["דמשה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-hiyya-b-rav-avya» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «moses» = true ∧
     (words.drop 10).take 4 = ["רוקא", "דמתחזיא", "לבי", "דינא"]) ∧
    (valid s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-hiyya-b-rav-avya» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «moses» = true ∧
     (words.drop 25).take 6 = ["ואקרינהו", "מה", "דכתיב", "בספר", "אורייתא", "דמשה"]) ∧
    (complete r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.SpittleSeenAndRecital
