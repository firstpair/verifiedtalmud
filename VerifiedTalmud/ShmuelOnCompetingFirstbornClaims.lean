import VerifiedTalmud.Catalog
/-! 127a:13. The presumed firstborn and the son named by the father differ. One and two are local identifiers for the sons. The reply calls for authorization. The model pairs each son with the other, without deciding who is firstborn or assigning shares. -/
namespace Talmud.ShmuelOnCompetingFirstbornClaims
open Catalog

def words : List String := ["שלחו", "ליה", "בני", "אקרא", "דאגמא", "לשמואל", "ילמדנו", "רבינו", "היו", "מוחזקין", "בזה", "שהוא", "בכור", "ואמר", "אביו", "על", "אחר", "בכור", "הוא", "מהו", "שלח", "להו", "כותבין", "הרשאה"]

abbrev claimants (presumed named : Nat) := [presumed,named]
abbrev authorizations (presumed named : Nat) := [(presumed,named),(named,presumed)]

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 5).take 1 = ["לשמואל"]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 8).take 11 = ["היו", "מוחזקין", "בזה", "שהוא", "בכור", "ואמר", "אביו", "על", "אחר", "בכור", "הוא"]) ∧
    ((claimants 1 2).Nodup ∧ (claimants 1 2).length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 20).take 4 = ["שלח", "להו", "כותבין", "הרשאה"]) ∧
    ((authorizations a b).map Prod.fst = claimants a b ∧ (authorizations a b).map Prod.snd = claimants b a) := by
  refine ⟨by decide, ?_⟩
  constructor <;> rfl

end Talmud.ShmuelOnCompetingFirstbornClaims
