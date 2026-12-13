import VerifiedTalmud.Catalog
/-! 90b:9–10. Rabbi Tarfon distinguishes the roles. For specified minimum numbers of each, a disjoint allocation is possible exactly when the court has at least the sum of the two minima. Rabbi Akiva counts every observer as a witness. For a court composed entirely of observers, increasing its size can never leave even one member free to judge under that assignment. -/
namespace Talmud.TarfonAndSeparateCourtRoles
open Catalog

def paragraph9 : List String := ["והתניא", "סנהדרין", "שראו", "אחד", "שהרג", "את", "הנפש", "מקצתן", "נעשו", "עדים", "ומקצתן", "נעשו", "דיינין", "דברי", "רבי", "טרפון", "ר'", "עקיבא", "אומר", "כולם", "עדים", "הם", "ואין", "עד", "נעשה", "דיין"]
def paragraph10 : List String := ["עד", "כאן", "לא", "קאמר", "ר'", "טרפון", "אלא", "דמקצתן", "נעשו", "עדים", "ומקצתן", "נעשו", "דיינין", "אבל", "עד", "נעשה", "דיין", "לא", "קאמר"]

def words : List String := paragraph9 ++ paragraph10
def partitionable (court witnesses judges : Nat) := ∃ w j, w + j = court ∧ witnesses ≤ w ∧ judges ≤ j

def inPassage (p : Person) : Bool :=
  if p = «rabbi-tarfon» then decide ((words.drop 14).take 2 = ["רבי", "טרפון"]) else
  if p = «rabbi-akiva» then decide ((words.drop 17).take 1 = ["עקיבא"]) else
  false

theorem textualCase (n w j : Nat) :
    (inPassage «rabbi-tarfon» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 7).take 6 = ["מקצתן", "נעשו", "עדים", "ומקצתן", "נעשו", "דיינין"] ∧
     (words.drop 39).take 6 = ["אבל", "עד", "נעשה", "דיין", "לא", "קאמר"]) ∧
    (partitionable n w j ↔ w+j ≤ n) := by
  refine ⟨by decide, ?_⟩
  unfold partitionable
  constructor
  · rintro ⟨a,b,h,g,k⟩; omega
  · intro h; exact ⟨w,n-w,by omega,by omega,by omega⟩

theorem consequence (n : Nat) :
    (inPassage «rabbi-tarfon» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 19).take 7 = ["כולם", "עדים", "הם", "ואין", "עד", "נעשה", "דיין"] ∧
     (words.drop 33).take 6 = ["דמקצתן", "נעשו", "עדים", "ומקצתן", "נעשו", "דיינין"]) ∧
    (¬ partitionable n n 1) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨a,b,h,g,k⟩; omega

end Talmud.TarfonAndSeparateCourtRoles
