import VerifiedTalmud.Catalog
/-! 67a:1–2. The first flag marks impurity from a corpse, the second impurity as a zav or leper. When the Paschal lamb is brought in impurity, zavin and lepers are sent out but those impure from a corpse are not. The flags are as before. Abaye objects that by this reasoning the verse could have omitted the leper; still, someone not impure from a corpse is sent out exactly when he has another impurity. -/
namespace Talmud.AbayeOnWhoIsSentOutAtAnImpurePesach
open Catalog

def paragraph1 : List String := ["אלא", "יש", "לך", "שעה", "שזבין", "ומצורעין", "משתלחין", "ואין", "טמאי", "מתים", "משתלחין", "ואיזה", "זה", "פסח", "הבא", "בטומאה"]
def paragraph2 : List String := ["אמר", "אביי", "אי", "הכי", "לימא", "נמי", "יאמר", "זב", "וטמאי", "מתים", "ואל", "יאמר", "מצורע", "ואני", "אומר", "זב", "משתלח", "מצורע", "לא", "כ\"ש", "אלא", "יש", "לך", "שעה", "שמצורעין", "משתלחין", "ואין", "זבין", "וטמאי", "מתים", "משתלחין", "ואיזה", "זה", "פסח", "הבא", "בטומאה"]

def words : List String := paragraph1 ++ paragraph2
abbrev sentOutAtImpurePesach (corpseImpure otherImpurity : Bool) : Bool := otherImpurity && !corpseImpure

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 17).take 1 = ["אביי"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 1).take 10 = ["יש", "לך", "שעה", "שזבין", "ומצורעין", "משתלחין", "ואין", "טמאי", "מתים", "משתלחין"]) ∧
    (sentOutAtImpurePesach true o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (o : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 16).take 4 = ["אמר", "אביי", "אי", "הכי"]) ∧
    (sentOutAtImpurePesach false o = o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.AbayeOnWhoIsSentOutAtAnImpurePesach
