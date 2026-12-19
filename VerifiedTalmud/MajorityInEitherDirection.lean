import VerifiedTalmud.Catalog
/-! 117b:11–12. In Rabbi Nehemiah’s comparison among witnesses of the specified class, record the prevailing report. Leave an equal count undecided by this test. Exchange the two tallies. A majority supporting permission corresponds exactly to a majority opposing it in the reversed case. -/
namespace Talmud.MajorityInEitherDirection
open Catalog

def paragraph11 : List String := ["שנים", "אומרים", "מת", "וכו':", "מאי", "קמשמע", "לן", "בפסולי", "עדות", "וכדר'", "נחמיה", "דאזיל", "בתר", "רוב", "דעות", "היינו", "הך"]
def paragraph12 : List String := ["מהו", "דתימא", "כי", "אזלינן", "בתר", "רוב", "דעות", "לחומרא", "אבל", "לקולא", "לא", "קמ\"ל:"]

def words : List String := paragraph11 ++ paragraph12
def verdict (yes no : Nat) := if no < yes then some true else if yes < no then some false else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-nehemiyah» then decide ((words.drop 9).take 2 = ["וכדר'", "נחמיה"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 0).take 3 = ["שנים", "אומרים", "מת"] ∧
     (words.drop 7).take 2 = ["בפסולי", "עדות"] ∧
     (words.drop 11).take 4 = ["דאזיל", "בתר", "רוב", "דעות"]) ∧
    (verdict 2 1 = some true ∧ verdict 1 2 = some false ∧ verdict n n = none) := by
  refine ⟨by decide, ?_⟩
  simp [verdict]

theorem consequence (a b : Nat) :
    (inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 19).take 10 = ["כי", "אזלינן", "בתר", "רוב", "דעות", "לחומרא", "אבל", "לקולא", "לא", "קמ\"ל:"]) ∧
    (verdict a b = some true ↔ verdict b a = some false) := by
  refine ⟨by decide, ?_⟩
  unfold verdict
  split <;> split <;> simp_all <;> omega

end Talmud.MajorityInEitherDirection
