import VerifiedTalmud.Catalog
/-! 22b:7–9. As Rav Pineḥas said in Rav Pappa’s name: when the father has repented, he again acts as “your people.” The flags are that he acts as one of the people and that he repented. Even so, he now acts as one of the people, and that suffices. -/
namespace Talmud.MamzerFatherWhoRepented
open Catalog

def paragraph7 : List String := ["וחייב", "על", "מכתו:", "אמאי", "קרי", "כאן", "(שמות", "כב,", "כז)", "ונשיא", "בעמך", "לא", "תאור", "בעושה", "מעשה", "עמך"]
def paragraph8 : List String := ["כדאמר", "רב", "פנחס", "משמיה", "דרב", "פפא", "בעושה", "תשובה", "הכא", "נמי", "כשעשה", "תשובה"]
def paragraph9 : List String := ["והאי", "בר", "תשובה", "הוא", "והתנן", "שמעון", "בן", "מנסיא", "אומר", "איזהו", "(קהלת", "א,", "טו)", "מעוות", "לא", "יוכל", "לתקון", "זה", "הבא", "על", "הערוה", "והוליד", "ממנה", "ממזר", "השתא", "מיהא", "עושה", "מעשה", "עמך", "הוא:"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev sonLiable (fatherActsAsPeople repented : Bool) : Bool := fatherActsAsPeople || repented

def inPassage (p : Person) : Bool :=
  if p = «rav-pinehas» then decide ((words.drop 16).take 3 = ["כדאמר", "רב", "פנחס"]) else
  if p = «rav-pappa» then decide ((words.drop 19).take 3 = ["משמיה", "דרב", "פפא"]) else
  if p = «rabbi-shimon-b-menasya» then decide ((words.drop 33).take 4 = ["שמעון", "בן", "מנסיא", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rav-pinehas» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rabbi-shimon-b-menasya» = true ∧
     (words.drop 22).take 2 = ["בעושה", "תשובה"]) ∧
    (sonLiable false true = true ∧ sonLiable false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    (inPassage «rav-pinehas» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rabbi-shimon-b-menasya» = true ∧
     (words.drop 52).take 5 = ["השתא", "מיהא", "עושה", "מעשה", "עמך"]) ∧
    (sonLiable true r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.MamzerFatherWhoRepented
