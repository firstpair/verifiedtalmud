import VerifiedTalmud.Catalog
/-! 85a:13–14. Three sages walk ahead and two follow. The two who follow, Levi HaSadar and Rabbi Yishmael son of Rabbi Elazar ben Azarya, have no catalog entries. The flag records certainty about the threat. The householder may act in either case, and Rabbi Yishmael argues from this to saving life on Shabbat. -/
namespace Talmud.SavingLifeOnTheRoad
open Catalog

def paragraph13 : List String := ["וכבר", "היה", "ר'", "ישמעאל", "ורבי", "עקיבא", "ורבי", "אלעזר", "בן", "עזריה", "מהלכין", "בדרך", "ולוי", "הסדר", "ורבי", "ישמעאל", "בנו", "של", "רבי", "אלעזר", "בן", "עזריה", "מהלכין", "אחריהן", "נשאלה", "שאלה", "זו", "בפניהם", "מניין", "לפקוח", "נפש", "שדוחה", "את", "השבת"]
def paragraph14 : List String := ["נענה", "ר'", "ישמעאל", "ואמר", "(שמות", "כב,", "א)", "אם", "במחתרת", "ימצא", "הגנב", "ומה", "זה", "שספק", "על", "ממון", "בא", "ספק", "על", "נפשות", "בא", "ושפיכות", "דמים", "מטמא", "את", "הארץ", "וגורם", "לשכינה", "שתסתלק", "מישראל", "ניתן", "להצילו", "בנפשו", "ק\"ו", "לפקוח", "נפש", "שדוחה", "את", "השבת"]

def words : List String := paragraph13 ++ paragraph14
abbrev mayStop (_certainThreat : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 3).take 3 = ["ישמעאל", "ורבי", "עקיבא"]) else
  if p = «rabbi-akiva» then decide ((words.drop 4).take 2 = ["ורבי", "עקיבא"]) else
  if p = «rabbi-elazar-b-azaryah» then decide ((words.drop 6).take 4 = ["ורבי", "אלעזר", "בן", "עזריה"]) else
  false

theorem textualCase (f b : Nat) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-elazar-b-azaryah» = true ∧
     (words.drop 10).take 4 = ["מהלכין", "בדרך", "ולוי", "הסדר"]) ∧
    (f = 3 → b = 2 → f + b = 5) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (c : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-elazar-b-azaryah» = true ∧
     (words.drop 45).take 10 = ["ומה", "זה", "שספק", "על", "ממון", "בא", "ספק", "על", "נפשות", "בא"]) ∧
    (mayStop c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.SavingLifeOnTheRoad
