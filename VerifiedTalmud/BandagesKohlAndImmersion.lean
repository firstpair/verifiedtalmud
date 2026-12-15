import VerifiedTalmud.Catalog
/-! 67a:4–6. The input counts days since bloodletting. Up to three days they do not interpose; after that they do. The first flag marks kohl on the eyelid, the second fluttering eyes. Kohl inside the eye does not interpose; on the lid it does, unless her eyes flutter. -/
namespace Talmud.BandagesKohlAndImmersion
open Catalog

def paragraph4 : List String := ["אמר", "רמי", "בר", "אבא", "הני", "רבדי", "דכוסילתא", "עד", "תלתא", "יומי", "לא", "חייצי", "מכאן", "ואילך", "חייצי"]
def paragraph5 : List String := ["אמר", "מר", "עוקבא", "לפלוף", "שבעין", "לח", "אינו", "חוצץ", "יבש", "חוצץ", "אימתי", "נקרא", "יבש", "משעה", "שמתחיל", "לירק"]
def paragraph6 : List String := ["אמר", "שמואל", "כחול", "שבתוך", "העין", "אינו", "חוצץ", "ושעל", "גבי", "העין", "חוצץ", "אם", "היו", "עיניה", "פורחות", "אפי'", "על", "גבי", "העין", "אינו", "חוצץ"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev interposes (days : Nat) : Bool := decide (3 < days)
abbrev kohlInterposes (onLid fluttering : Bool) : Bool := onLid && !fluttering

def inPassage (p : Person) : Bool :=
  if p = «rami-b-abba» then decide ((words.drop 0).take 4 = ["אמר", "רמי", "בר", "אבא"]) else
  if p = «mar-ukva» then decide ((words.drop 15).take 3 = ["אמר", "מר", "עוקבא"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 31).take 2 = ["אמר", "שמואל"]) else
  false

theorem textualCase  :
    (inPassage «rami-b-abba» = true ∧
     inPassage «mar-ukva» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 7).take 5 = ["עד", "תלתא", "יומי", "לא", "חייצי"]) ∧
    (interposes 3 = false ∧ interposes 4 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool) :
    (inPassage «rami-b-abba» = true ∧
     inPassage «mar-ukva» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 33).take 5 = ["כחול", "שבתוך", "העין", "אינו", "חוצץ"]) ∧
    (kohlInterposes false f = false ∧ kohlInterposes true false = true ∧ kohlInterposes true true = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.BandagesKohlAndImmersion
