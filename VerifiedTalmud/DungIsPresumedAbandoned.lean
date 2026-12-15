import VerifiedTalmud.Catalog
/-! 48a:15–16. The flag says he declared the obstacle ownerless. For Shmuel every obstacle is a pit; for Rav only once he declared it ownerless. The first flag says the obstacle is ordinary dung, the second that he declared it ownerless; ordinary dung is presumed abandoned. -/
namespace Talmud.DungIsPresumedAbandoned
open Catalog

def paragraph15 : List String := ["הניחא", "לשמואל", "דאמר", "כל", "תקלה", "בור", "הוא", "אלא", "לרב", "דאמר", "עד", "דמפקר", "ליה", "מאי", "איכא", "למימר"]
def paragraph16 : List String := ["אמרי", "סתם", "גללים", "אפקורי", "מפקיר", "להו"]

def words : List String := paragraph15 ++ paragraph16
abbrev pitLiability (p : Person) (abandoned : Bool) : Bool := if p = «shmuel-(amora)» then true else abandoned
abbrev presumedAbandoned (ordinaryDung explicit : Bool) : Bool := ordinaryDung || explicit

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 1).take 1 = ["לשמואל"]) else
  if p = «rav» then decide ((words.drop 8).take 1 = ["לרב"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     (words.drop 0).take 7 = ["הניחא", "לשמואל", "דאמר", "כל", "תקלה", "בור", "הוא"]) ∧
    (pitLiability «shmuel-(amora)» b = true ∧ pitLiability «rav» b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     (words.drop 17).take 5 = ["סתם", "גללים", "אפקורי", "מפקיר", "להו"]) ∧
    (presumedAbandoned a b = true ↔ (a = true ∨ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.DungIsPresumedAbandoned
