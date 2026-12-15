import VerifiedTalmud.Catalog
/-! 103b:9–10. The number counts labors performed; the flag marks that they all fall under one lapse of awareness. Rabbi Yosei (the Tanna) reads “one” and “these” to allow one sin-offering for many. “From one” and “of these” make one that is many and many that are one: under separate awareness each act needs its own offering. -/
namespace Talmud.OneThatIsTheseAndTheseThatAreOne
open Catalog

def paragraph9 : List String := ["ר'", "יוסי", "אומר", "ועשה", "אחת", "ועשה", "הנה", "פעמים", "שחייב", "אחת", "על", "כולן", "ופעמים", "שחייב", "על", "כל", "אחת", "ואחת"]
def paragraph10 : List String := ["א\"ר", "יוסי", "בר'", "חנינא", "מ\"ט", "דר'", "יוסי", "אחת", "מאחת", "הנה", "מהנה", "אחת", "שהיא", "הנה", "והנה", "שהיא", "אחת"]

def words : List String := paragraph9 ++ paragraph10
abbrev offerings (acts : Nat) (oneAwareness : Bool) : Nat := if oneAwareness then 1 else acts

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 0).take 2 = ["ר'", "יוסי"]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 19).take 3 = ["יוסי", "בר'", "חנינא"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 7).take 5 = ["פעמים", "שחייב", "אחת", "על", "כולן"]) ∧
    (offerings n true = 1) := by
  refine ⟨by decide, ?_⟩
  simp [offerings]

theorem consequence (n : Nat) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 29).take 6 = ["אחת", "שהיא", "הנה", "והנה", "שהיא", "אחת"]) ∧
    (offerings n false = n) := by
  refine ⟨by decide, ?_⟩
  simp [offerings]

end Talmud.OneThatIsTheseAndTheseThatAreOne
