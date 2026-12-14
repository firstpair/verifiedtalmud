import VerifiedTalmud.Catalog
/-! 79b:9–10. The first flag says the fit blood was mixed with blood of exudate, the second that Rav Pappa’s reading holds. On his reading Rabbi Eliezer is lenient only with exudate, so the mishna rightly states the unfit-blood case separately. On Rav Zevid’s reading Rabbi Eliezer disagrees in both cases, so the two clauses share one ruling and the mishna should have combined them. Only Rav Pappa’s reading tells them apart. -/
namespace Talmud.PappaZevidExudateClauses
open Catalog

def paragraph9 : List String := ["בשלמא", "לרב", "פפא", "היינו", "דקתני", "נתערב", "בדם", "הפסולין", "ישפך", "לאמה", "(או)", "בדם", "התמצית", "ישפך", "לאמה"]
def paragraph10 : List String := ["אלא", "לרב", "זביד", "ליערבינהו", "וליתנינהו", "קשיא:"]

def words : List String := paragraph9 ++ paragraph10
abbrev eliezerLenient (exudate pappaReading : Bool) : Bool := exudate || !pappaReading

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 0).take 3 = ["בשלמא", "לרב", "פפא"]) else
  if p = «rav-zevid» then decide ((words.drop 15).take 3 = ["אלא", "לרב", "זביד"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-zevid» = true ∧
     (words.drop 5).take 10 = ["נתערב", "בדם", "הפסולין", "ישפך", "לאמה", "(או)", "בדם", "התמצית", "ישפך", "לאמה"]) ∧
    (eliezerLenient false true = false ∧ eliezerLenient true v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-zevid» = true ∧
     (words.drop 15).take 5 = ["אלא", "לרב", "זביד", "ליערבינהו", "וליתנינהו"]) ∧
    (eliezerLenient false false = eliezerLenient true false ∧ eliezerLenient false true ≠ eliezerLenient true true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PappaZevidExudateClauses
