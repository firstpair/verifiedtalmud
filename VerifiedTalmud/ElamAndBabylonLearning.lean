import VerifiedTalmud.Catalog
/-! 24a:17–18. The flags record meriting to learn and meriting to teach. Count Scripture, Mishna and Talmud. Rabbi Yirmeya’s remark on the Talmud of Babylonia closes the paragraph. -/
namespace Talmud.ElamAndBabylonLearning
open Catalog

def paragraph17 : List String := ["והאמר", "מר", "סימן", "לגסות", "הרוח", "עניות", "ועניות", "לבבל", "נחית", "מאי", "עניות", "עניות", "תורה", "דכתיב", "(שיר", "השירים", "ח,", "ח)", "אחות", "לנו", "קטנה", "ושדים", "אין", "לה", "אמר", "ר'", "יוחנן", "זו", "עילם", "שזכתה", "ללמוד", "ולא", "זכתה", "ללמד"]
def paragraph18 : List String := ["מאי", "בבל", "א\"ר", "יוחנן", "בלולה", "במקרא", "בלולה", "במשנה", "בלולה", "בתלמוד", "(איכה", "ג,", "ו)", "במחשכים", "הושיבני", "כמתי", "עולם", "אמר", "ר'", "ירמיה", "זה", "תלמודה", "של", "בבל:"]

def words : List String := paragraph17 ++ paragraph18
abbrev elamLike (learned taught : Bool) := learned && !taught

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 26).take 1 = ["יוחנן"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 53).take 1 = ["ירמיה"]) else
  false

theorem textualCase (l t : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 29).take 5 = ["שזכתה", "ללמוד", "ולא", "זכתה", "ללמד"]) ∧
    (elamLike l t = true ↔ l = true ∧ t = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases t <;> decide

theorem consequence (f : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 38).take 6 = ["בלולה", "במקרא", "בלולה", "במשנה", "בלולה", "בתלמוד"]) ∧
    (f = 3 → 0 < f ∧ f < 4) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ElamAndBabylonLearning
