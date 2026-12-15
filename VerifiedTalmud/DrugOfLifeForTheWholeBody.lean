import VerifiedTalmud.Catalog
/-! 54a:8. A drug given by flesh and blood is good for one part of the body and harmful to another. The first flag is that the giver is the Holy One; the second that the drug was meant for this part of the body. Rav Yehuda son of Rabbi Ḥiyya is taken to be the catalog's Yehuda bar Ḥiyya. The Holy One gave the Torah to Israel as an elixir of life for the whole body, so it heals every part, whichever part is considered. -/
namespace Talmud.DrugOfLifeForTheWholeBody
open Catalog

def words : List String := ["אמר", "רב", "יהודה", "בר'", "חייא", "בא", "וראה", "שלא", "כמדת", "הקב\"ה", "מדת", "בשר", "ודם", "מדת", "בשר", "ודם", "אדם", "נותן", "סם", "לחבירו", "לזה", "יפה", "ולזה", "קשה", "אבל", "הקב\"ה", "אינו", "כן", "נתן", "תורה", "לישראל", "סם", "חיים", "לכל", "גופו", "שנאמר", "ולכל", "בשרו", "מרפא"]

abbrev heals (divine thisPart : Bool) : Bool := divine || thisPart

def inPassage (p : Person) : Bool :=
  if p = «yehudah-b-hiyya» then decide ((words.drop 2).take 3 = ["יהודה", "בר'", "חייא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «yehudah-b-hiyya» = true ∧
     (words.drop 20).take 4 = ["לזה", "יפה", "ולזה", "קשה"]) ∧
    (heals d true = true ∧ heals false false = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (p : Bool) :
    (inPassage «yehudah-b-hiyya» = true ∧
     (words.drop 31).take 4 = ["סם", "חיים", "לכל", "גופו"]) ∧
    (heals true p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.DrugOfLifeForTheWholeBody
