import VerifiedTalmud.Catalog
/-! 77b:4–5. Abaye lists the ingredients, cooked together, and the patient is brought into a marble house, or if there is none into a house whose wall is seven and a half bricks thick. The flag marks the marble house. Three hundred cups are poured on his head, and four myrtle leaves are used to lift each foot of the insect. -/
namespace Talmud.AbayeCureForRaatan
open Catalog

def paragraph4 : List String := ["מאי", "סימניה", "דלפן", "עיניה", "ודייבי", "נחיריה", "ואיתי", "ליה", "רירא", "מפומיה", "ורמו", "דידבי", "עילויה", "ומאי", "אסותיה", "אמר", "אביי", "פילא", "ולודנא", "גירדא", "דאגוזא", "וגירדא", "דאשפא", "וכליל", "מלכא", "ומתחלא", "דדיקלא", "סומקא", "ושליק", "להו", "בהדי", "הדדי", "ומעייל", "ליה", "לביתא", "דשישא", "ואי", "לא", "איכא", "ביתא", "דשישא", "מעייל", "ליה", "לביתא", "דשב", "לבני", "ואריחא"]
def paragraph5 : List String := ["ונטיל", "ליה", "תלת", "מאה", "כסי", "על", "רישיה", "עד", "דרפיא", "ארעיתא", "דמוחיה", "וקרע", "למוחיה", "ומייתי", "ארבע", "טרפי", "דאסא", "ומדלי", "כל", "חד", "כרעא", "ומותיב", "חד", "ושקיל", "בצבתא", "וקלי", "ליה", "דאי", "לא", "הדר", "עילויה"]

def words : List String := paragraph4 ++ paragraph5
abbrev cups : Nat := 300
abbrev leaves : Nat := 4
abbrev cure (p : Person) (marbleHouse : Bool) : String := if p = «abaye» then (if marbleHouse then "marble house" else "house of seven bricks") else "none"

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 16).take 1 = ["אביי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 15).take 4 = ["אמר", "אביי", "פילא", "ולודנא"]) ∧
    (cure «abaye» true = "marble house" ∧ cure «abaye» false = "house of seven bricks") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «abaye» = true ∧
     (words.drop 47).take 7 = ["ונטיל", "ליה", "תלת", "מאה", "כסי", "על", "רישיה"]) ∧
    (cups + leaves + n = 304 + n) := by
  refine ⟨by decide, ?_⟩
  unfold cups leaves
  omega

end Talmud.AbayeCureForRaatan
