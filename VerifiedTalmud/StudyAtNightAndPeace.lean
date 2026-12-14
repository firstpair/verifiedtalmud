import VerifiedTalmud.Catalog
/-! 32b:6. The flags record whether the person studies Torah and whether he does so at night. The verse “pour out your heart like water before the face of the Lord” is read of night study. The flags record whether the people are Torah scholars and whether they are “taught of the Lord.” Reading “your children” as “your builders,” scholars taught of God bring great peace. -/
namespace Talmud.StudyAtNightAndPeace
open Catalog

def words : List String := ["תנא", "רבי", "חייא", "כל", "העוסק", "בתורה", "בלילה", "שכינה", "כנגדו", "שנאמר", "(איכה", "ב", "יט)", "קומי", "רוני", "בלילה", "לראש", "אשמורות", "שפכי", "כמים", "לבך", "נכח", "פני", "ה'", "(וגו')", "אמר", "ר\"א", "בן", "עזריה", "תלמידי", "חכמים", "מרבים", "שלום", "בעולם", "שנאמר", "(ישעיהו", "נד,", "יג)", "וכל", "בניך", "לימודי", "ה'", "ורב", "שלום", "בניך:"]

abbrev presenceFacing (studies atNight : Bool) := studies && atNight
abbrev increasePeace (scholars taughtByGod : Bool) := scholars && taughtByGod

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((words.drop 1).take 2 = ["רבי", "חייא"]) else
  if p = «rabbi-elazar-b-azaryah» then decide ((words.drop 27).take 2 = ["בן", "עזריה"]) else
  false

theorem textualCase (s n : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     inPassage «rabbi-elazar-b-azaryah» = true ∧
     (words.drop 3).take 6 = ["כל", "העוסק", "בתורה", "בלילה", "שכינה", "כנגדו"]) ∧
    (presenceFacing s n = true ↔ s = true ∧ n = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases n <;> decide

theorem consequence (s t : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     inPassage «rabbi-elazar-b-azaryah» = true ∧
     (words.drop 29).take 5 = ["תלמידי", "חכמים", "מרבים", "שלום", "בעולם"]) ∧
    (increasePeace s t = true ↔ s = true ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases t <;> decide

end Talmud.StudyAtNightAndPeace
