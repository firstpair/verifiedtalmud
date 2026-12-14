import VerifiedTalmud.Catalog
/-! 19b:10–12. A true flag means the person knows that he sinned and lacks only the detail. The flags record certainty of a sin and knowledge of which sin it was. Either lack suffices in this model. -/
namespace Talmud.DoubtWhetherAndDoubtWhich
open Catalog

def paragraph10 : List String := ["א\"ר", "יהודה", "פוטרו", "היה", "רבי", "יהושע", "אף", "מאשם", "תלוי:", "תניא", "א\"ר", "יהודה", "פוטרו", "היה", "רבי", "יהושע", "אף", "מאשם", "תלוי", "שנאמר", "(ויקרא", "ה,", "א)", "כי", "תחטא", "ולא", "ידע", "פרט", "לזה", "שידע", "שחטא", "אמר", "לו", "ר\"ש", "זהו", "שמביא", "אשם", "תלוי", "שנאמר", "(ויקרא", "ה,", "יז)", "ועשה", "ולא", "ידע", "וזה", "לא", "ידע", "במה", "עשה"]
def paragraph11 : List String := ["אבל", "ספק", "אכל", "חלב", "ספק", "לא", "אכל", "צא", "ושאל", "עליו", "אם", "מביא", "אשם", "תלוי", "אם", "לאו", "מאי", "הוי", "עלה"]
def paragraph12 : List String := ["ת\"ש", "חטא", "ולא", "ידע", "במה", "חטא", "או", "ספק", "חטא", "ספק", "לא", "חטא", "מביא", "אשם", "תלוי", "מאן", "שמענא", "ליה", "דאמר", "חטא", "ואין", "ידוע", "במאי", "חטא", "מביא", "אשם", "תלוי", "ר\"ש", "וקא", "תני", "ספק", "חטא", "ספק", "לא", "חטא", "מביא", "אשם", "תלוי", "שמע", "מינה", "ס\"ל", "לרבי", "שמעון", "ספק", "חטא", "ספק", "לא", "חטא", "מביא", "אשם", "תלוי:"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev excluded (knewHeSinned : Bool) := knewHeSinned
abbrev provisional (sureOfSin knowsWhich : Bool) := !sureOfSin || !knowsWhich

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 1).take 1 = ["יהודה"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 5).take 1 = ["יהושע"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 111).take 1 = ["שמעון"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 23).take 8 = ["כי", "תחטא", "ולא", "ידע", "פרט", "לזה", "שידע", "שחטא"]) ∧
    (excluded k = true ↔ k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (k : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 76).take 8 = ["ספק", "חטא", "ספק", "לא", "חטא", "מביא", "אשם", "תלוי"]) ∧
    (provisional false k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.DoubtWhetherAndDoubtWhich
