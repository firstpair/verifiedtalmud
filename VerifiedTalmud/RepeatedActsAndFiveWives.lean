import VerifiedTalmud.Catalog
/-! 15a:15–16. The first flag selects Rabbi Eliezer’s view and the second marks acts with one and the same woman. The Sages count such acts as one. With different women each act is counted even by the Sages, which is the concession stated. -/
namespace Talmud.RepeatedActsAndFiveWives
open Catalog

def paragraph15 : List String := ["ת\"ר", "בא", "עליה", "וחזר", "ובא", "עליה", "וחזר", "ובא", "עליה", "חייב", "על", "כל", "אחת", "ואחת", "דברי", "ר'", "אליעזר", "וחכמים", "אומרים", "אינו", "חייב", "אלא", "אחת"]
def paragraph16 : List String := ["ומודים", "חכמים", "לר'", "אליעזר", "בבא", "על", "ה'", "נשיו", "נדות", "בבת", "אחת", "שהוא", "חייב", "על", "כל", "אחת", "ואחת", "הואיל", "והוא", "גרם", "להן"]

def words : List String := paragraph15 ++ paragraph16
abbrev offerings (eliezerView sameWoman : Bool) (acts : Nat) : Nat := if eliezerView || !sameWoman then acts else 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 16).take 1 = ["אליעזר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 9).take 6 = ["חייב", "על", "כל", "אחת", "ואחת", "דברי"]) ∧
    (offerings true s 3 = 3 ∧ offerings false true 3 = 1) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (v : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 34).take 10 = ["שהוא", "חייב", "על", "כל", "אחת", "ואחת", "הואיל", "והוא", "גרם", "להן"]) ∧
    (offerings v false 5 = 5) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.RepeatedActsAndFiveWives
