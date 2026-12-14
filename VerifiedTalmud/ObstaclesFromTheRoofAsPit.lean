import VerifiedTalmud.Catalog
/-! 6a:5–7. The first flag marks the declaration of ownerlessness, the second Shmuel’s view; once declared ownerless it is Pit for Rav and for Shmuel alike. Shmuel derives all obstacles in the public domain from Pit (second flag), so for him it is Pit whether or not it was declared ownerless. -/
namespace Talmud.ObstaclesFromTheRoofAsPit
open Catalog

def paragraph5 : List String := ["ואלא", "בתר", "דנייחי", "אי", "דאפקרינהו", "בין", "לרב", "בין", "לשמואל", "היינו", "בור"]
def paragraph6 : List String := ["מאי", "שנא", "בור", "שכן", "תחילת", "עשייתו", "לנזק", "וממונך", "ושמירתן", "עליך", "הני", "נמי", "תחילת", "עשייתן", "לנזק", "וממונך", "ושמירתן", "עליך"]
def paragraph7 : List String := ["אלא", "דלא", "אפקרינהו", "לשמואל", "דאמר", "כולם", "מבורו", "למדנו", "היינו", "בור"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev isPit (declaredOwnerless followsShmuel : Bool) := declaredOwnerless || followsShmuel

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 5).take 3 = ["בין", "לרב", "בין"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 7).take 3 = ["בין", "לשמואל", "היינו"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 3).take 8 = ["אי", "דאפקרינהו", "בין", "לרב", "בין", "לשמואל", "היינו", "בור"]) ∧
    (isPit true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (o : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 32).take 5 = ["לשמואל", "דאמר", "כולם", "מבורו", "למדנו"]) ∧
    (isPit o true = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.ObstaclesFromTheRoofAsPit
