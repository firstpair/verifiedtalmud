import VerifiedTalmud.Catalog
/-! 45b:8–9. Count the first version and the reversed version. Mar bar Ḥiyya, who teaches it, has no catalog entry. The flag records that Rav really said the ruling Rabbi Ḥiyya bar Yosef reported. -/
namespace Talmud.RavRulingBeforeShmuel
open Catalog

def paragraph8 : List String := ["מר", "בר", "חייא", "מתני", "איפכא", "דריאה", "ככבדא", "דכבדא", "כריאה", "דליבא", "פליגי"]
def paragraph9 : List String := ["אזל", "רבי", "חייא", "בר", "יוסף", "אמרה", "לשמעתא", "דרב", "קמיה", "דשמואל", "א\"ל", "אי", "הכי", "אמר", "אבא", "לא", "ידע", "בטרפות", "ולא", "כלום:"]

def words : List String := paragraph8 ++ paragraph9
abbrev versions (reversed : Bool) : Nat := if reversed then 2 else 1
abbrev shmuelVerdict (ravSaidIt : Bool) := ravSaidIt

def inPassage (p : Person) : Bool :=
  if p = «rav-hiyya-b-yosef» then decide ((words.drop 13).take 3 = ["חייא", "בר", "יוסף"]) else
  if p = «rav» then decide ((words.drop 18).take 1 = ["דרב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 20).take 1 = ["דשמואל"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-hiyya-b-yosef» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 3).take 2 = ["מתני", "איפכא"]) ∧
    (versions r = 2 ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-hiyya-b-yosef» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 22).take 9 = ["אי", "הכי", "אמר", "אבא", "לא", "ידע", "בטרפות", "ולא", "כלום:"]) ∧
    (shmuelVerdict s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.RavRulingBeforeShmuel
