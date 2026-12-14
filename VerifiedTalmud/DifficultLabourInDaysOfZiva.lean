import VerifiedTalmud.Catalog
/-! 36b:4–7. The first flag marks the days of niddah and the second blood in difficult labour. Rava: in the days of niddah she is a niddah; in the days of ziva labour blood is pure. Rabbi Yitzḥak holds that blood of difficult labour is nothing, while Rav makes her a niddah for the day and Shmuel suspects relief; only Rabbi Yitzḥak’s view is modeled here. -/
namespace Talmud.DifficultLabourInDaysOfZiva
open Catalog

def paragraph4 : List String := ["גמ׳", "אטו", "כל", "המקשה", "נדה", "היא"]
def paragraph5 : List String := ["אמר", "רב", "נדה", "ליומא", "ושמואל", "אמר", "חיישינן", "שמא", "תשפה"]
def paragraph6 : List String := ["ור'", "יצחק", "אמר", "המקשה", "אינה", "כלום", "והקתני", "המקשה", "נדה"]
def paragraph7 : List String := ["אמר", "רבא", "בימי", "נדה", "נדה", "בימי", "זיבה", "טהורה", "והתניא", "המקשה", "בימי", "נדה", "נדה", "בימי", "זיבה", "טהורה"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7
abbrev impureRava (niddahDays difficultLabour : Bool) := niddahDays || !difficultLabour
abbrev impureYitzhak (niddahDays difficultLabour : Bool) := !difficultLabour && niddahDays

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 6).take 2 = ["אמר", "רב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 10).take 2 = ["ושמואל", "אמר"]) else
  if p = «rabbi-yitzhak» then decide ((words.drop 16).take 2 = ["יצחק", "אמר"]) else
  if p = «rava» then decide ((words.drop 24).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     inPassage «rava» = true ∧
     (words.drop 26).take 6 = ["בימי", "נדה", "נדה", "בימי", "זיבה", "טהורה"]) ∧
    (impureRava true l = true ∧ impureRava false true = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (n : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     inPassage «rava» = true ∧
     (words.drop 18).take 3 = ["המקשה", "אינה", "כלום"]) ∧
    (impureYitzhak n true = false ∧ impureYitzhak n false = n) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.DifficultLabourInDaysOfZiva
