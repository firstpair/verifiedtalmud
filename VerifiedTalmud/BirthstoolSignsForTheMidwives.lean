import VerifiedTalmud.Catalog
/-! 11b:14–16. The flags mark a woman kneeling to give birth and her thighs growing cold like stones. Both together signal the moment of birth. Rabbi Ḥanan (א״ר חנן) is linked to the catalog’s only Rabbi Ḥanan entry, an assumed identification. The flags mark the start of the birth and a face turned downward. A son emerges face down and a daughter face up, so the midwives could know at once. -/
namespace Talmud.BirthstoolSignsForTheMidwives
open Catalog

def paragraph14 : List String := ["(שמות", "א,", "טז)", "ויאמר", "בילדכן", "את", "העבריות", "וגו'", "מאי", "אבנים", "א\"ר", "חנן", "סימן", "גדול", "מסר", "להן", "אמר", "להן", "בשעה", "שכורעת", "לילד", "יריכותיה", "מצטננות", "כאבנים"]
def paragraph15 : List String := ["ואית", "דאמר", "כדכתיב", "(ירמיהו", "יח,", "ג)", "וארד", "בית", "היוצר", "והנה", "הוא", "עושה", "מלאכה", "על", "האבנים", "מה", "יוצר", "זה", "ירך", "מכאן", "וירך", "מכאן", "וסדן", "באמצע", "אף", "אשה", "ירך", "מכאן", "וירך", "מכאן", "והולד", "באמצע"]
def paragraph16 : List String := ["(שמות", "א,", "טז)", "אם", "בן", "הוא", "והמתן", "אותו", "א\"ר", "חנינא", "סימן", "גדול", "מסר", "להן", "בן", "פניו", "למטה", "בת", "פניה", "למעלה"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev aboutToDeliver (kneeling thighsCold : Bool) := kneeling && thighsCold
abbrev isSon (born faceDown : Bool) := born && faceDown

def inPassage (p : Person) : Bool :=
  if p = «rebbi-hanan» then decide ((words.drop 10).take 2 = ["א\"ר", "חנן"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 64).take 2 = ["א\"ר", "חנינא"]) else
  false

theorem textualCase (k c : Bool) :
    (inPassage «rebbi-hanan» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 18).take 6 = ["בשעה", "שכורעת", "לילד", "יריכותיה", "מצטננות", "כאבנים"]) ∧
    (aboutToDeliver true true = true ∧ aboutToDeliver false c = false ∧ aboutToDeliver k false = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases c <;> decide

theorem consequence (f : Bool) :
    (inPassage «rebbi-hanan» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 70).take 6 = ["בן", "פניו", "למטה", "בת", "פניה", "למעלה"]) ∧
    (isSon true true = true ∧ isSon true false = false ∧ isSon false f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.BirthstoolSignsForTheMidwives
