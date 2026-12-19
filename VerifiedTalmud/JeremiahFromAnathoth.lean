import VerifiedTalmud.Catalog
/-! 94b:20. The question continues at 95a:1. After stripping the Hebrew prefixes “from” and “in”, both references identify Anathoth. Compare the actual location word in Isaiah with the location after the initial preposition in Jeremiah. This concerns the verbal link alone. -/
namespace Talmud.JeremiahFromAnathoth
open Catalog

def words : List String := ["מאי"]

def context95ap1 : List String := ["(ישעיהו", "י,", "ל)", "עניה", "ענתות", "עתיד", "ירמיה", "בן", "חלקיה", "ומתנבא", "עלה", "מענתות", "דכתיב", "(ירמיהו", "א,", "א)", "דברי", "ירמיהו", "בן", "חלקיהו", "מן", "הכהנים", "אשר", "בענתות", "בארץ", "בנימין"]
def place (n : Nat) := (context95ap1[n]?.getD "").toList
def inPassage (p : Person) : Bool :=
  if p = «jeremiah» then decide ((context95ap1.drop 6).take 3 = ["ירמיה", "בן", "חלקיה"]) else
  false

theorem textualCase  :
    (inPassage «jeremiah» = true ∧
     (words.drop 0).take 1 = ["מאי"]) ∧
    (place 11 = "מענתות".toList ∧ (place 11).tail = (place 23).tail) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «jeremiah» = true ∧
     (words.drop 0).take 1 = ["מאי"]) ∧
    (place 4 = "ענתות".toList ∧ (place 23).tail = place 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JeremiahFromAnathoth
