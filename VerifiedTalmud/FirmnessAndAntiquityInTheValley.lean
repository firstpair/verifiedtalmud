import VerifiedTalmud.Catalog
/-! 46b:1–2. Numbers and Micah support firmness through rocks and foundations. The alternative turns to Jeremiah for antiquity. The next inference rests on the same term appearing in the heifer and bird passages. It is independent of the two senses of eitan. -/
namespace Talmud.FirmnessAndAntiquityInTheValley
open Catalog

def paragraph1 : List String := ["(במדבר", "כד,", "כא)", "איתן", "מושבך", "ושים", "בסלע", "קנך", "ואומר", "(מיכה", "ו,", "ב)", "שמעו", "הרים", "את", "ריב", "ה'", "והאיתנים", "מוסדי", "ארץ", "אחרים", "אומרים", "מנין", "לאיתן", "שהוא", "ישן", "שנאמר", "(ירמיהו", "ה,", "טו)", "גוי", "איתן", "הוא", "גוי", "מעולם", "הוא"]
def paragraph2 : List String := ["ועורפין", "אותה", "בקופיץ", "מאחוריה", "מ\"ט", "גמר", "עריפה", "עריפה", "מחטאת", "העוף"]

def words : List String := paragraph1 ++ paragraph2
abbrev eitan483 (other : Bool) := if other then ("Jeremiah","ancient") else ("Numbers and Micah","firm")
abbrev shared483 := ["עריפה","עריפה"]

def inPassage (p : Person) : Bool :=
  if p = «micah» then decide ((words.drop 9).take 1 = ["(מיכה"]) else
  if p = «jeremiah» then decide ((words.drop 27).take 1 = ["(ירמיהו"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «micah» = true ∧
     inPassage «jeremiah» = true ∧
     (words.drop 3).take 5 = ["איתן", "מושבך", "ושים", "בסלע", "קנך"] ∧
     (words.drop 17).take 3 = ["והאיתנים", "מוסדי", "ארץ"] ∧
     (words.drop 30).take 6 = ["גוי", "איתן", "הוא", "גוי", "מעולם", "הוא"]) ∧
    (eitan483 a = ("Jeremiah","ancient") ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «micah» = true ∧
     inPassage «jeremiah» = true ∧
     (words.drop 41).take 5 = ["גמר", "עריפה", "עריפה", "מחטאת", "העוף"]) ∧
    (shared483.length = 2 ∧ shared483[0]? = shared483[1]?) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FirmnessAndAntiquityInTheValley
