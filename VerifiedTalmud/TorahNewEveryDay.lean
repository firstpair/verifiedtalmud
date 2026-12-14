import VerifiedTalmud.Catalog
/-! 63b:10. Moses spoke at the end of forty years in the desert, counted from the giving at Sinai. The first flag marks one who studies Torah, the second the day of Sinai itself. For those who study, every day is like the day it was given. -/
namespace Talmud.TorahNewEveryDay
open Catalog

def words : List String := ["ועוד", "פתח", "ר'", "יהודה", "בכבוד", "תורה", "ודרש", "(דברים", "כז,", "ט)", "הסכת", "ושמע", "ישראל", "היום", "הזה", "נהיית", "לעם", "וכי", "אותו", "היום", "נתנה", "תורה", "לישראל", "והלא", "אותו", "יום", "סוף", "ארבעים", "שנה", "היה", "אלא", "ללמדך", "שחביבה", "תורה", "על", "לומדיה", "בכל", "יום", "ויום", "כיום", "שנתנה", "מהר", "סיני"]

abbrev elapsed (startYear endYear : Nat) : Nat := endYear - startYear
abbrev feelsNew (studies sameDayAsSinai : Bool) : Bool := studies || sameDayAsSinai

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 3).take 2 = ["יהודה", "בכבוד"]) else
  false

theorem textualCase (y : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 23).take 7 = ["והלא", "אותו", "יום", "סוף", "ארבעים", "שנה", "היה"]) ∧
    (y = 40 → elapsed 0 y = 40) := by
  refine ⟨by decide, ?_⟩
  unfold elapsed
  omega

theorem consequence (s d : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 39).take 4 = ["כיום", "שנתנה", "מהר", "סיני"]) ∧
    (feelsNew true d = true ∧ (feelsNew s d = false ↔ s = false ∧ d = false)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases d <;> decide

end Talmud.TorahNewEveryDay
