import VerifiedTalmud.Catalog
/-! 106b:9–10. The number is the value of the ox. The baraita gives double payment only, although eating an olive-bulk of meat would seem to need slaughter, which would bring the fivefold payment for an ox. The same definition. Without proper slaughter the fivefold payment does not arise, so the double payment of the baraita is less than the fivefold whenever the ox has value. -/
namespace Talmud.EatenStolenOxPaysDouble
open Catalog

def paragraph9 : List String := ["איתיביה", "רבי", "חייא", "בר", "אבא", "לר'", "יוחנן", "היכן", "שורי", "נגנב", "משביעך", "אני", "ואמר", "אמן", "והעדים", "מעידים", "אותו", "שאכלו", "משלם", "תשלומי", "כפל", "והא", "הכא", "דאי", "אפשר", "לכזית", "בשר", "בלא", "שחיטה", "וקתני", "משלם", "תשלומי", "כפל", "תשלומי", "כפל", "אין", "תשלומי", "ד'", "וה'", "לא"]
def paragraph10 : List String := ["הכא", "במאי", "עסקינן", "כגון", "שאכלו", "נבילה"]

def words : List String := paragraph9 ++ paragraph10
abbrev pays (value : Nat) (properSlaughter : Bool) : Nat := if properSlaughter then 5 * value else 2 * value

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 1).take 4 = ["רבי", "חייא", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 1 = ["יוחנן"]) else
  false

theorem textualCase (v : Nat) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 30).take 10 = ["משלם", "תשלומי", "כפל", "תשלומי", "כפל", "אין", "תשלומי", "ד'", "וה'", "לא"]) ∧
    (pays v false = 2 * v ∧ pays v true = 5 * v) := by
  refine ⟨by decide, ?_⟩
  simp [pays]

theorem consequence (v : Nat) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 43).take 3 = ["כגון", "שאכלו", "נבילה"]) ∧
    (v > 0 → pays v false < pays v true) := by
  refine ⟨by decide, ?_⟩
  intro h
  simp [pays]
  omega

end Talmud.EatenStolenOxPaysDouble
