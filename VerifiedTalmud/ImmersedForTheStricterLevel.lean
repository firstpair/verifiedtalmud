import VerifiedTalmud.Catalog
/-! 18b:2–4. Anything at a lower level but not purification offerings: immersion for the stricter permits the lighter. Each was treading impurity for the next level: Yosef ben Yo’ezer ate teruma in purity, so his cloth was impure for sacred food; Yoḥanan ben Gudgeda ate sacred food, so his was impure for purification water. The text spells יוסף; the catalog entry is Yose ben Yo’ezer. -/
namespace Talmud.ImmersedForTheStricterLevel
open Catalog

def paragraph2 : List String := ["טבל", "לחולין", "הוחזק", "לחולין", "אסור", "למעשר", "טבל", "למעשר", "הוחזק", "למעשר", "אסור", "לתרומה", "טבל", "לתרומה", "הוחזק", "לתרומה", "אסור", "לקודש", "טבל", "לקודש", "הוחזק", "לקודש", "אסור", "לחטאת", "טבל", "לחמור", "מותר", "לקל", "טבל", "ולא", "הוחזק", "כאילו", "לא", "טבל"]
def paragraph3 : List String := ["בגדי", "עם", "הארץ", "מדרס", "לפרושין", "בגדי", "פרושין", "מדרס", "לאוכלי", "תרומה", "בגדי", "אוכלי", "תרומה", "מדרס", "לקודש", "בגדי", "קודש", "מדרס", "לחטאת"]
def paragraph4 : List String := ["יוסף", "בן", "יועזר", "היה", "חסיד", "שבכהונה", "והיתה", "מטפחתו", "מדרס", "לקודש", "יוחנן", "בן", "גודגדא", "היה", "אוכל", "על", "טהרת", "הקודש", "כל", "ימיו", "והיתה", "מטפחתו", "מדרס", "לחטאת:"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev permittedFor (immersedFor target : Nat) : Bool := decide (target ≤ immersedFor)
abbrev midrasFor (eatsAt : Nat) : Nat := eatsAt + 1

def inPassage (p : Person) : Bool :=
  if p = «yose-b-yoezer» then decide ((words.drop 53).take 3 = ["יוסף", "בן", "יועזר"]) else
  if p = «rabbi-yohanan-b-gudgada» then decide ((words.drop 63).take 3 = ["יוחנן", "בן", "גודגדא"]) else
  false

theorem textualCase  :
    (inPassage «yose-b-yoezer» = true ∧
     inPassage «rabbi-yohanan-b-gudgada» = true ∧
     (words.drop 24).take 4 = ["טבל", "לחמור", "מותר", "לקל"]) ∧
    (permittedFor 3 2 = true ∧ permittedFor 3 4 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «yose-b-yoezer» = true ∧
     inPassage «rabbi-yohanan-b-gudgada» = true ∧
     (words.drop 59).take 4 = ["והיתה", "מטפחתו", "מדרס", "לקודש"]) ∧
    (midrasFor 2 = 3 ∧ midrasFor 3 = 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ImmersedForTheStricterLevel
