import VerifiedTalmud.Catalog
/-! 40b:9–10. The first flag marks a sacred matter, which is otherwise excluded there even in thought. The exception is speech that keeps another from a transgression. Rabbi Meir ruled for his student inside the bathhouse. Speech that prevents a transgression is allowed whatever its subject. -/
namespace Talmud.BathhouseSpeechToPreventSin
open Catalog

def paragraph9 : List String := ["היכי", "עביד", "הכי", "והאמר", "רבה", "בר", "בר", "חנה", "א\"ר", "יוחנן", "בכל", "מקום", "מותר", "להרהר", "חוץ", "מבית", "המרחץ", "ובית", "הכסא", "וכ\"ת", "בלשון", "חול", "א\"ל", "והאמר", "אביי", "דברים", "של", "חול", "מותר", "לאומרן", "בלשון", "קודש", "של", "קודש", "אסור", "לאומרן", "בלשון", "חול", "אפרושי", "מאיסורא", "שאני"]
def paragraph10 : List String := ["תדע", "דאמר", "רב", "יהודה", "אמר", "שמואל", "מעשה", "בתלמידו", "של", "ר'", "מאיר", "שנכנס", "אחריו", "לבית", "המרחץ", "ובקש", "להדיח", "קרקע", "ואמר", "לו", "אין", "מדיחין", "לסוך", "לו", "קרקע", "אמר", "לו", "אין", "סכין", "אלמא", "אפרושי", "מאיסורא", "שאני", "הכא", "נמי", "לאפרושי", "מאיסורא", "שאני"]

def words : List String := paragraph9 ++ paragraph10
abbrev allowedInBathhouse (sacred preventsTransgression : Bool) := !sacred || preventsTransgression

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 4).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 9).take 1 = ["יוחנן"]) else
  if p = «abaye» then decide ((words.drop 24).take 1 = ["אביי"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 43).take 2 = ["רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 46).take 1 = ["שמואל"]) else
  if p = «rabbi-meir» then decide ((words.drop 51).take 1 = ["מאיר"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 10).take 9 = ["בכל", "מקום", "מותר", "להרהר", "חוץ", "מבית", "המרחץ", "ובית", "הכסא"]) ∧
    (allowedInBathhouse true p = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 70).take 4 = ["אלמא", "אפרושי", "מאיסורא", "שאני"]) ∧
    (allowedInBathhouse s true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.BathhouseSpeechToPreventSin
