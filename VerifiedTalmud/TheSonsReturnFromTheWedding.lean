import VerifiedTalmud.Catalog
/-! 9a:5. The possessive refers to Rabban Gamliel in the aligned Mishnah. Model the late return strictly between midnight and dawn. The incident introduces the question of Shema. The interval calculation leaves the ruling to the answer. -/
namespace Talmud.TheSonsReturnFromTheWedding
open Catalog

def words : List String := ["מעשה", "שבאו", "בניו", "וכו':"]

abbrev window561 (midnight dawn now : Nat) := midnight < now ∧ now < dawn

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 2).take 1 = ["בניו"]) else
  false

theorem textualCase (m d t : Nat) :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 0).take 4 = ["מעשה", "שבאו", "בניו", "וכו':"]) ∧
    (window561 m d t → m < d) := by
  refine ⟨by decide, ?_⟩
  unfold window561
  omega

theorem consequence (m d : Nat) :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 0).take 4 = ["מעשה", "שבאו", "בניו", "וכו':"]) ∧
    (window561 m d (m+1) ↔ m+1 < d) := by
  refine ⟨by decide, ?_⟩
  unfold window561
  omega

end Talmud.TheSonsReturnFromTheWedding
