import VerifiedTalmud.Catalog
/-! 130a:8–9. Record the two rulings in this paragraph. Rav Yehuda transmits Shmuel’s. Rava also supplies the scriptural reason in the next paragraph. -/
namespace Talmud.BerokahInheritanceRuling
open Catalog

def paragraph8 : List String := ["אמר", "רב", "יהודה", "אמר", "שמואל", "הלכה", "כרבי", "יוחנן", "בן", "ברוקה", "וכן", "אמר", "רבא", "הלכה", "כר'", "יוחנן", "בן", "ברוקה"]
def paragraph9 : List String := ["אמר", "רבא", "מאי", "טעמיה", "דרבי", "יוחנן", "בן", "ברוקה", "אמר", "קרא", "(דברים", "כא,", "טז)", "והיה", "ביום", "הנחילו", "את", "בניו", "התורה", "נתנה", "רשות", "לאב", "להנחיל", "לכל", "מי", "שירצה"]

def words : List String := paragraph8 ++ paragraph9
abbrev follows (p : Person) : Option Person := if p = «shmuel-(amora)» ∨ p = «rava» then some «rabbi-yohanan-b-berokah» else none

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 2 = ["רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 4).take 1 = ["שמואל"]) else
  if p = «rabbi-yohanan-b-berokah» then decide ((words.drop 7).take 3 = ["יוחנן", "בן", "ברוקה"]) else
  if p = «rava» then decide ((words.drop 12).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yohanan-b-berokah» = true ∧
     inPassage «rava» = true ∧
     (words.drop 5).take 5 = ["הלכה", "כרבי", "יוחנן", "בן", "ברוקה"]) ∧
    (follows «shmuel-(amora)» = some «rabbi-yohanan-b-berokah» ∧ follows «rava» = some «rabbi-yohanan-b-berokah») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yohanan-b-berokah» = true ∧
     inPassage «rava» = true ∧
     (words.drop 36).take 8 = ["התורה", "נתנה", "רשות", "לאב", "להנחיל", "לכל", "מי", "שירצה"]) ∧
    (follows «shmuel-(amora)» = follows «rava») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BerokahInheritanceRuling
