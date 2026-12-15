import VerifiedTalmud.Catalog
/-! 80b:9–10. The surplus value the produce adds is assessed; with it land is bought and he eats its produce. The first flag marks attached produce, the second that he took detached produce first. Attached produce is his; detached produce goes to whoever takes it first. -/
namespace Talmud.LeviratePropertyProduce
open Catalog

def paragraph9 : List String := ["המחוברין", "בקרקע", "אמר", "ר\"מ", "שמין", "אותן", "כמה", "הן", "יפין", "בפירות", "וכמה", "הן", "יפין", "בלא", "פירות", "והמותר", "ילקח", "בהן", "קרקע", "והוא", "אוכל", "פירות"]
def paragraph10 : List String := ["וחכ\"א", "פירות", "המחוברין", "בקרקע", "שלו", "התלושין", "מן", "הקרקע", "כל", "הקודם", "זכה", "בהן", "קדם", "הוא", "זכה", "קדמה", "היא", "ילקח", "בהן", "קרקע", "והוא", "אוכל", "פירות"]

def words : List String := paragraph9 ++ paragraph10
abbrev surplus (withFruit withoutFruit : Nat) : Nat := withFruit - withoutFruit
abbrev levirKeeps (attached heFirst : Bool) : Bool := attached || heFirst

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 2).take 2 = ["אמר", "ר\"מ"]) else
  false

theorem textualCase (w d : Nat) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 4).take 11 = ["שמין", "אותן", "כמה", "הן", "יפין", "בפירות", "וכמה", "הן", "יפין", "בלא", "פירות"]) ∧
    (surplus (w + d) w = d) := by
  refine ⟨by decide, ?_⟩
  unfold surplus
  omega

theorem consequence (f : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 30).take 4 = ["כל", "הקודם", "זכה", "בהן"]) ∧
    (levirKeeps true f = true ∧ levirKeeps false false = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.LeviratePropertyProduce
