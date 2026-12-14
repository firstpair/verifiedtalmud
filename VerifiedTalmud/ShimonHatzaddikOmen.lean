import VerifiedTalmud.Catalog
/-! 39b:3. The flags record white garments and the elder leaving with him. Let f be the day the illness began and d the day of death, counting seven days of illness. -/
namespace Talmud.ShimonHatzaddikOmen
open Catalog

def words : List String := ["תנו", "רבנן", "אותה", "שנה", "שמת", "בה", "שמעון", "הצדיק", "אמר", "להם", "בשנה", "זו", "הוא", "מת", "אמרו", "לו", "מניין", "אתה", "יודע", "אמר", "להם", "בכל", "יום", "הכפורים", "היה", "מזדמן", "לי", "זקן", "אחד", "לבוש", "לבנים", "ועטוף", "לבנים", "נכנס", "עמי", "ויצא", "עמי", "והיום", "נזדמן", "לי", "זקן", "אחד", "לבוש", "שחורים", "ועטוף", "שחורים", "נכנס", "עמי", "ולא", "יצא", "עמי", "אחר", "הרגל", "חלה", "שבעה", "ימים", "ומת"]

abbrev usual (white exited : Bool) := white && exited

def inPassage (p : Person) : Bool :=
  if p = «shimon-hatzaddik» then decide ((words.drop 6).take 2 = ["שמעון", "הצדיק"]) else
  false

theorem textualCase (w e : Bool) :
    (inPassage «shimon-hatzaddik» = true ∧
     (words.drop 29).take 8 = ["לבוש", "לבנים", "ועטוף", "לבנים", "נכנס", "עמי", "ויצא", "עמי"] ∧
     (words.drop 42).take 9 = ["לבוש", "שחורים", "ועטוף", "שחורים", "נכנס", "עמי", "ולא", "יצא", "עמי"]) ∧
    (usual w e = false ↔ w = false ∨ e = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases e <;> decide

theorem consequence (d f : Nat) :
    (inPassage «shimon-hatzaddik» = true ∧
     (words.drop 53).take 4 = ["חלה", "שבעה", "ימים", "ומת"]) ∧
    (d = f + 7 → d - f = 7) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ShimonHatzaddikOmen
