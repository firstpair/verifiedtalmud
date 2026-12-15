import VerifiedTalmud.Catalog
/-! 55a:1–2. Kinds: 0 burnt offering, 1 peace offering. An animal found between Jerusalem and Migdal Eder is presumed a burnt offering if male, a peace offering if female. Rabbi Oshaya says the finder must pay their value in case they are burnt offerings, and the mishna follows Rabbi Meir, who holds that consecrated property is desacralized even deliberately. -/
namespace Talmud.AnimalFoundNearJerusalem
open Catalog

def paragraph1 : List String := ["תנן", "התם", "בהמה", "שנמצאת", "מירושלים", "למגדל", "עדר", "וכמדתה", "לכל", "רוח", "זכרים", "עולות", "נקבות", "זבחי", "שלמים"]
def paragraph2 : List String := ["אלא", "זכרים", "עולות", "הוא", "דהוו", "זבחי", "שלמים", "לא", "הוו", "אמר", "ר'", "אושעיא", "הכא", "בבא", "לחוב", "בדמיהן", "עסקינן", "והכי", "קאמר", "חיישינן", "שמא", "עולות", "ורבי", "מאיר", "היא", "דאמר", "הקדש", "במזיד", "מתחלל"]

def words : List String := paragraph1 ++ paragraph2
abbrev presumed (male : Bool) : Nat := if male then 0 else 1
abbrev explainsBy (p : Person) : Option Person := if p = «rabbi-oshaya» then some «rabbi-meir» else none
abbrev deliberateDesacralizes (p : Person) : Bool := decide (p = «rabbi-meir»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-oshaya» then decide ((words.drop 25).take 2 = ["ר'", "אושעיא"]) else
  if p = «rabbi-meir» then decide ((words.drop 37).take 2 = ["ורבי", "מאיר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-oshaya» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 10).take 5 = ["זכרים", "עולות", "נקבות", "זבחי", "שלמים"]) ∧
    (presumed true = 0 ∧ presumed false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-oshaya» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 24).take 8 = ["אמר", "ר'", "אושעיא", "הכא", "בבא", "לחוב", "בדמיהן", "עסקינן"]) ∧
    (explainsBy «rabbi-oshaya» = some «rabbi-meir» ∧ deliberateDesacralizes «rabbi-meir» = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AnimalFoundNearJerusalem
