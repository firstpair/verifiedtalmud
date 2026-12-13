import VerifiedTalmud.Catalog
/-! 56b:2. The identification in the passage gives the same father, Jonathan, whether the son is looked up as Merib Baal or as Mephibosheth. On either name for the son, the second link in the modeled genealogy reaches Saul. The epithet in the exposition skips the intermediate generation. -/
namespace Talmud.MeribBaalAndMephibosheth
open Catalog

def words : List String := ["היינו", "דכתיב", "(דברי", "הימים", "א", "ח,", "לד)", "ובן", "יהונתן", "מריב", "בעל", "וכי", "מריב", "בעל", "שמו", "והלא", "מפיבשת", "שמו", "אלא", "מתוך", "שעשה", "מריבה", "עם", "בעליו", "יצתה", "בת", "קול", "ואמרה", "לו", "נצא", "בר", "נצא", "נצא", "הא", "דאמרן", "בר", "נצא", "דכתיב", "(שמואל", "א", "טו,", "ה)", "ויבא", "שאול", "עד", "עיר", "עמלק", "וירב", "בנחל", "אמר", "רבי", "מני", "על", "עסקי", "נחל"]

def bearer (name : String) : Option Person := if name = "מריב בעל" || name = "מפיבשת" then some «mefiboshet» else none
def father (p : Person) : Option Person := if p = «mefiboshet» then some «jonathan1» else if p = «jonathan1» then some «king-saul» else none

def inPassage (p : Person) : Bool :=
  if p = «jonathan1» then decide ((words.drop 8).take 1 = ["יהונתן"]) else
  if p = «mefiboshet» then decide ((words.drop 16).take 1 = ["מפיבשת"]) else
  if p = «king-saul» then decide ((words.drop 43).take 1 = ["שאול"]) else
  false

theorem textualCase  :
    (inPassage «jonathan1» = true ∧
     inPassage «mefiboshet» = true ∧
     inPassage «king-saul» = true ∧
     (words.drop 7).take 4 = ["ובן", "יהונתן", "מריב", "בעל"] ∧
     (words.drop 11).take 7 = ["וכי", "מריב", "בעל", "שמו", "והלא", "מפיבשת", "שמו"]) ∧
    ((bearer "מריב בעל").bind father = some «jonathan1» ∧ (bearer "מפיבשת").bind father = some «jonathan1») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : String) :
    (inPassage «jonathan1» = true ∧
     inPassage «mefiboshet» = true ∧
     inPassage «king-saul» = true ∧
     (words.drop 29).take 3 = ["נצא", "בר", "נצא"] ∧
     (words.drop 42).take 7 = ["ויבא", "שאול", "עד", "עיר", "עמלק", "וירב", "בנחל"]) ∧
    ((n = "מריב בעל" ∨ n = "מפיבשת") → ((bearer n).bind father).bind father = some «king-saul» ∧ (bearer n).bind father ≠ some «king-saul») := by
  refine ⟨by decide, ?_⟩
  rintro (rfl|rfl) <;> decide

end Talmud.MeribBaalAndMephibosheth
