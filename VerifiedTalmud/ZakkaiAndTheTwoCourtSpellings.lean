import VerifiedTalmud.Catalog
import VerifiedTalmud.ElazarAndTheCourtOutsideYavneh
/-! 29b:5–6. The shared run of twenty-one words ends just before the court designation. It occupies two full words here and one abbreviated token in the parallel before that discussion continues. Under the four cumulative conditions stated for Jerusalem, access is decisive exactly if the city already meets the sight, hearing and proximity requirements. -/
namespace Talmud.ZakkaiAndTheTwoCourtSpellings
open Catalog

def paragraph5 : List String := ["מתני׳", "יום", "טוב", "של", "ר\"ה", "שחל", "להיות", "בשבת", "במקדש", "היו", "תוקעין", "אבל", "לא", "במדינה", "משחרב", "בהמ\"ק", "התקין", "רבן", "יוחנן", "בן", "זכאי", "שיהו", "תוקעין", "בכל", "מקום", "שיש", "בו", "ב\"ד", "אמר", "רבי", "אלעזר", "לא", "התקין", "רבן", "יוחנן", "בן", "זכאי", "אלא", "ביבנה", "בלבד", "אמרו", "לו", "אחד", "יבנה", "ואחד", "כל", "מקום", "שיש", "בו", "בית", "דין"]
def paragraph6 : List String := ["ועוד", "זאת", "היתה", "ירושלים", "יתירה", "על", "יבנה", "שכל", "עיר", "שהיא", "רואה", "ושומעת", "וקרובה", "ויכולה", "לבוא", "תוקעין", "וביבנה", "לא", "היו", "תוקעין", "אלא", "בב\"ד", "בלבד:"]

def words : List String := paragraph5 ++ paragraph6
def other := ElazarAndTheCourtOutsideYavneh.paragraph14
def city (see hear near access : Bool) := see && hear && near && access

def inPassage (p : Person) : Bool :=
  if p = «rabban-yochanan-b-zakkai» then decide ((words.drop 17).take 4 = ["רבן", "יוחנן", "בן", "זכאי"]) else
  false

theorem textualCase  :
    (inPassage «rabban-yochanan-b-zakkai» = true ∧
     (words.drop 28).take 9 = ["אמר", "רבי", "אלעזר", "לא", "התקין", "רבן", "יוחנן", "בן", "זכאי"] ∧
     (words.drop 42).take 9 = ["אחד", "יבנה", "ואחד", "כל", "מקום", "שיש", "בו", "בית", "דין"]) ∧
    ((paragraph5.drop 28).take 21 = other.take 21 ∧ (paragraph5.drop 49).length = 2 ∧ paragraph5[49]? ≠ other[21]?) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s h n : Bool) :
    (inPassage «rabban-yochanan-b-zakkai» = true ∧
     (words.drop 61).take 5 = ["רואה", "ושומעת", "וקרובה", "ויכולה", "לבוא"] ∧
     (words.drop 67).take 7 = ["וביבנה", "לא", "היו", "תוקעין", "אלא", "בב\"ד", "בלבד:"]) ∧
    (city s h n true ≠ city s h n false ↔ s = true ∧ h = true ∧ n = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases h <;> cases n <;> decide

end Talmud.ZakkaiAndTheTwoCourtSpellings
