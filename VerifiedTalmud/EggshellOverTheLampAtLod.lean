import VerifiedTalmud.Catalog
/-! 29b:6–7. The first flag marks a tube attached to the lamp beforehand and the second the careful household of Nit’za. The Rabbis say Nit’za’s household was careful, so the silence of the elders proves nothing for others. Rabbi Yehuda is the Tanna Rabbi Yehuda bar Ilai. The first flag marks a marble floor and the second the decree extending to ordinary floors. A marble floor is forbidden because of ordinary floors. Avin of Tzippori, who dragged the bench, has no catalog entry; the catalog writes Rabbi Yitzḥak’s father אליעזר. -/
namespace Talmud.EggshellOverTheLampAtLod
open Catalog

def paragraph6 : List String := ["תניא", "א\"ר", "יהודה", "פעם", "אחת", "שבתינו", "בעליית", "בית", "נתזה", "בלוד", "והביאו", "לנו", "שפופרת", "של", "ביצה", "ומלאנוה", "שמן", "ונקבנוה", "והנחנוה", "על", "פי", "הנר", "והיה", "שם", "ר\"ט", "וזקנים", "ולא", "אמרו", "לנו", "דבר", "אמרו", "לו", "משם", "ראיה", "שאני", "בית", "נתזה", "דזריזין", "הן"]
def paragraph7 : List String := ["אבין", "ציפוראה", "גרר", "ספסלא", "בעיליתא", "דשישא", "לעילא", "מרבי", "יצחק", "בן", "אלעזר", "א\"ל", "אי", "שתוקי", "לך", "כדשתיקו", "ליה", "חבריא", "לר'", "יהודה", "נפיק", "מיניה", "חורבא", "גזירה", "עליתא", "דשישא", "אטו", "עליתא", "דעלמא"]

def words : List String := paragraph6 ++ paragraph7
abbrev allowedTube (attachedBefore carefulHousehold : Bool) := attachedBefore || carefulHousehold
abbrev mayDragBench (marbleFloor decreeOnAll : Bool) := marbleFloor && !decreeOnAll

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 2).take 3 = ["יהודה", "פעם", "אחת"]) else
  if p = «rabbi-yitzhak-b-elazar» then decide ((words.drop 46).take 4 = ["מרבי", "יצחק", "בן", "אלעזר"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yitzhak-b-elazar» = true ∧
     (words.drop 34).take 5 = ["שאני", "בית", "נתזה", "דזריזין", "הן"]) ∧
    (allowedTube false true = true ∧ allowedTube false false = false ∧ allowedTube true c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yitzhak-b-elazar» = true ∧
     (words.drop 62).take 6 = ["גזירה", "עליתא", "דשישא", "אטו", "עליתא", "דעלמא"]) ∧
    (mayDragBench m true = false ∧ mayDragBench true false = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.EggshellOverTheLampAtLod
