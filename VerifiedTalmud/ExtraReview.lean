import VerifiedTalmud.Catalog
/-! SOURCE Chagigah 9b:10–11. MODELING Compare only the two fares. The analogy gives no rate for other distances and assigns no price to study. -/
namespace Talmud.ExtraReview
open Catalog

def study : List String := ["מאה", "פעמים", "לשונה", "פרקו", "מאה", "ואחד"]
def market : List String := ["עשרה", "פרסי", "בזוזא", "חד", "עשר", "פרסי", "בתרי", "זוזי"]

def reply (teacher questioner : Person) (ordinary extra : Nat) :=
  teacher = «hillel» ∧ questioner = «ben-he-he» ∧ ordinary = 100 ∧ extra = 101
def fares (d p : Nat) := d = 10 ∧ p = 1 ∨ d = 11 ∧ p = 2
theorem oneMore (n m d p e q : Nat) (h : reply «hillel» «ben-he-he» n m)
    (a : fares d p) (b : fares e q) (lt : d < e) :
    m - n = e - d ∧ q = 2*p ∧ e < 2*d := by
  unfold reply at h
  unfold fares at a b
  omega
theorem notProportional (d p e q : Nat) (a : fares d p) (b : fares e q) (lt : d < e) :
    d*q > e*p := by
  rcases a with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases b with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega
theorem quotedCounts : reply «hillel» «ben-he-he» 100 101 ∧ fares 10 1 ∧ fares 11 2 ∧
    study.take 2 = ["מאה","פעמים"] ∧ study.drop 4 = ["מאה","ואחד"] := by
  unfold reply fares
  decide

end Talmud.ExtraReview
