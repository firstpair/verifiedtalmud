import VerifiedTalmud.Catalog
/-! 3a:6–7. By Reish Lakish’s reasoning none by Torah law, since signed witnesses count as examined; the Rabbis required two, and for a bill of divorce they were lenient with one to prevent desertion. With one witness the husband could come and contest it, which two would prevent; the answer cites Rabbi Yoḥanan and Rabbi Ḥanina (taken as Rabbi Ḥanina bar Ḥama) on how many must be present. -/
namespace Talmud.RatifyingABillOfDivorceWithOneWitness
open Catalog

def paragraph6 : List String := ["בדין", "הוא", "דבקיום", "שטרות", "נמי", "לא", "ליבעי", "כדר\"ל", "דאמר", "ר\"ל", "עדים", "החתומים", "על", "השטר", "נעשו", "כמי", "שנחקרה", "עדותן", "בב\"ד", "ורבנן", "הוא", "דאצרוך", "והכא", "משום", "עיגונא", "אקילו", "בה", "רבנן"]
def paragraph7 : List String := ["האי", "קולא", "הוא", "חומרא", "הוא", "דאי", "מצרכת", "ליה", "תרי", "לא", "אתי", "בעל", "מערער", "ופסיל", "ליה", "חד", "אתי", "בעל", "ומערער", "ופסיל", "ליה", "כיון", "דאמר", "מר", "בפני", "כמה", "נותנו", "לה", "רבי", "יוחנן", "ורבי", "חנינא", "חד", "אמר", "בפני", "שנים", "וחד", "אמר", "בפני", "ג'", "מעיקרא", "מידק", "דייק", "ולא", "אתי", "לאורועי", "נפשיה"]

def words : List String := paragraph6 ++ paragraph7
abbrev ratifiers (rabbinicRule agunahLeniency : Bool) : Nat := if !rabbinicRule then 0 else if agunahLeniency then 1 else 2
abbrev contestable (witnesses : Nat) : Bool := witnesses == 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 8).take 2 = ["דאמר", "ר\"ל"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 57).take 3 = ["יוחנן", "ורבי", "חנינא"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 58).take 3 = ["ורבי", "חנינא", "חד"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 22).take 6 = ["והכא", "משום", "עיגונא", "אקילו", "בה", "רבנן"]) ∧
    (ratifiers false a = 0 ∧ ratifiers true true = 1 ∧ ratifiers true false = 2) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 33).take 8 = ["דאי", "מצרכת", "ליה", "תרי", "לא", "אתי", "בעל", "מערער"]) ∧
    (contestable (ratifiers true true) = true ∧ contestable 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RatifyingABillOfDivorceWithOneWitness
