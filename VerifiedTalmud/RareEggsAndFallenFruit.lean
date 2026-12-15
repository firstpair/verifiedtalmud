import VerifiedTalmud.Catalog
/-! 2b:12–15. Model rarity as sufficient to block this precaution even if the analogy would otherwise hold. Restrict the analogy to a newly laid egg. The status of fallen fruit is the premise under inquiry. -/
namespace Talmud.RareEggsAndFallenFruit
open Catalog

def paragraph12 : List String := ["ומי", "גזרינן", "והא", "תניא", "השוחט", "את", "התרנגולת", "ומצא", "בה", "ביצים", "גמורות", "מותרות", "לאכלן", "ביום", "טוב", "ואם", "איתא", "ליגזר", "משום", "הנך", "דמתילדן", "ביומיהן"]
def paragraph13 : List String := ["אמר", "ליה", "ביצים", "גמורות", "במעי", "אמן", "מילתא", "דלא", "שכיחא", "היא", "ומילתא", "דלא", "שכיחא", "לא", "גזרו", "בה", "רבנן"]
def paragraph14 : List String := ["רב", "יוסף", "אמר", "גזרה", "משום", "פירות", "הנושרין"]
def paragraph15 : List String := ["א\"ל", "אביי", "פירות", "הנושרין", "טעמא", "מאי"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15
abbrev extend (common analogous : Bool) := common && analogous
abbrev viaFruit (fruitBarred laid : Bool) := fruitBarred && laid

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 39).take 3 = ["רב", "יוסף", "אמר"]) else
  if p = «abaye» then decide ((words.drop 46).take 2 = ["א\"ל", "אביי"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 7).take 8 = ["ומצא", "בה", "ביצים", "גמורות", "מותרות", "לאכלן", "ביום", "טוב"] ∧
     (words.drop 32).take 7 = ["ומילתא", "דלא", "שכיחא", "לא", "גזרו", "בה", "רבנן"]) ∧
    (extend false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (f : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 39).take 7 = ["רב", "יוסף", "אמר", "גזרה", "משום", "פירות", "הנושרין"] ∧
     (words.drop 48).take 4 = ["פירות", "הנושרין", "טעמא", "מאי"]) ∧
    (viaFruit f true = f ∧ viaFruit f false = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.RareEggsAndFallenFruit
