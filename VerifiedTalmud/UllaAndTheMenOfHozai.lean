import VerifiedTalmud.Catalog
/-! 22a:11–12. The flags mark that Ulla acted out of fear for his life and that he approved the killing. Rabbi Yoḥanan says he saved his own life, so fear excuses even approval. The flags mark that the place is Babylonia and that the people are in exile. The trembling, angry heart of the curse is written of Babylonia. -/
namespace Talmud.UllaAndTheMenOfHozai
open Catalog

def paragraph11 : List String := ["עולא", "במיסקיה", "לארעא", "דישראל", "איתלוו", "ליה", "תרין", "בני", "חוזאי", "בהדיה", "קם", "חד", "שחטיה", "לחבריה", "אמר", "ליה", "לעולא", "יאות", "עבדי", "אמר", "ליה", "אין", "ופרע", "ליה", "בית", "השחיטה", "כי", "אתא", "לקמיה", "דרבי", "יוחנן", "אמר", "ליה", "דילמא", "חס", "ושלום", "אחזיקי", "ידי", "עוברי", "עבירה", "אמר", "ליה", "נפשך", "הצלת"]
def paragraph12 : List String := ["קא", "תמה", "רבי", "יוחנן", "מכדי", "כתיב", "ונתן", "ה'", "לך", "שם", "לב", "רגז", "בבבל", "כתיב", "אמר", "ליה", "ההוא", "שעתא"]

def words : List String := paragraph11 ++ paragraph12
abbrev excused (feared approved : Bool) : Bool := feared || !approved
abbrev tremblingHeart (inBabylon exile : Bool) : Bool := inBabylon && exile

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 16).take 1 = ["לעולא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 30).take 1 = ["יוחנן"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 40).take 4 = ["אמר", "ליה", "נפשך", "הצלת"]) ∧
    (excused true a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (b e : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 54).take 4 = ["לב", "רגז", "בבבל", "כתיב"]) ∧
    (tremblingHeart b e = true → b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases e <;> decide

end Talmud.UllaAndTheMenOfHozai
