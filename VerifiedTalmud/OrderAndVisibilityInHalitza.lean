import VerifiedTalmud.Catalog
/-! 49b:11. Read the verse with its embedded gloss. The visible spittle requirement is stated after the spitting and before the final response. In Rav Yehuda’s explanation, compare removal and spitting with all other steps, including the later response, held in place. Only their relative order varies. -/
namespace Talmud.OrderAndVisibilityInHalitza
open Catalog

def words : List String := ["ונגשה", "יבמתו", "אליו", "לעיני", "הזקנים", "וחלצה", "נעלו", "וירקה", "בפניו", "רוק", "הנראה", "לדיינין", "וענתה", "ואמרה", "ככה", "יעשה", "לאיש", "וגו'", "ונקרא", "שמו", "בישראל", "וגו'"]

def context49bp12 : List String := ["ואמר", "רב", "יהודה", "מצות", "חליצה", "קוראה", "וקורא", "חולצת", "ורוקקת", "וקוראה"]
def context49bp13 : List String := ["והוינן", "בה", "מאי", "קמ\"ל", "מתניתין", "היא", "הא", "קמ\"ל", "מצוה", "הכי", "ואי", "אפיך", "לית", "לן", "בה", "תניא", "נמי", "הכי", "בין", "שהקדים", "חליצה", "לרקיקה", "או", "רקיקה", "לחליצה", "מה", "שעשה", "עשוי"]
def prescribed (shoe spit response : Nat) := shoe < spit ∧ spit < response
def orderAllowed (shoe spit response : Nat) := shoe ≠ spit ∧ max shoe spit < response
def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((context49bp12.drop 0).take 3 = ["ואמר", "רב", "יהודה"]) else
  false

theorem textualCase  :
    ((words.drop 5).take 4 = ["וחלצה", "נעלו", "וירקה", "בפניו"] ∧
     (words.drop 9).take 3 = ["רוק", "הנראה", "לדיינין"] ∧
     (words.drop 12).take 2 = ["וענתה", "ואמרה"]) ∧
    (words.idxOf "וחלצה" < words.idxOf "וירקה" ∧ words.idxOf "וירקה" < words.idxOf "רוק" ∧ words.idxOf "לדיינין" < words.idxOf "וענתה" ∧ words.idxOf "וענתה" < words.length) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (x y z : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 5).take 4 = ["וחלצה", "נעלו", "וירקה", "בפניו"]) ∧
    (((context49bp12.drop 7).take 3 = ["חולצת", "ורוקקת", "וקוראה"] ∧ (context49bp13.drop 18).take 10 = ["בין", "שהקדים", "חליצה", "לרקיקה", "או", "רקיקה", "לחליצה", "מה", "שעשה", "עשוי"]) ∧ ((orderAllowed x y z ∧ ¬ prescribed x y z) ↔ y < x ∧ x < z)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold orderAllowed prescribed
  omega

end Talmud.OrderAndVisibilityInHalitza
