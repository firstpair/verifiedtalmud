import VerifiedTalmud.Catalog
/-! 21b:3–5. The first flag marks dry stones and the second a large fire, which serves for moist ones. The first flag marks a Festival, when fuel may be handled. The second marks carrying them on bread, the answer given for Shabbat on the strength of Shmuel’s statement. -/
namespace Talmud.DateStonesOnFestivalAndShabbat
open Catalog

def paragraph3 : List String := ["אמר", "ליה", "אביי", "לרב", "יוסף", "ולרבי", "יוסי", "הגלילי", "דאמר", "לכם", "ולא", "לכלבים", "הני", "סופלי", "לחיותא", "היכי", "שדינן", "להו", "ביום", "טוב"]
def paragraph4 : List String := ["אמר", "ליה", "הואיל", "וחזו", "להסקה", "תינח", "ביבישתא", "ברטיבתא", "מאי", "איכא", "למימר", "אמר", "ליה", "חזו", "להיסק", "גדול"]
def paragraph5 : List String := ["תינח", "בי\"ט", "בשבת", "מאי", "איכא", "למימר", "מטלטלינן", "להו", "אגב", "ריפתא", "כדשמואל", "דאמר", "שמואל", "עושה", "אדם", "כל", "צרכו", "בפת"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev fitForFuel (dry largeFire : Bool) := dry || largeFire
abbrev movable (festival onBread : Bool) := festival || onBread

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 5 = ["אמר", "ליה", "אביי", "לרב", "יוסף"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 3).take 2 = ["לרב", "יוסף"]) else
  if p = «rabbi-yose-hagelili» then decide ((words.drop 5).take 3 = ["ולרבי", "יוסי", "הגלילי"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 46).take 3 = ["כדשמואל", "דאמר", "שמואל"]) else
  false

theorem textualCase (d l : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 25).take 6 = ["תינח", "ביבישתא", "ברטיבתא", "מאי", "איכא", "למימר"] ∧
     (words.drop 33).take 3 = ["חזו", "להיסק", "גדול"]) ∧
    (fitForFuel d l = false ↔ (d = false ∧ l = false)) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases l <;> decide

theorem consequence (f b : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 42).take 4 = ["מטלטלינן", "להו", "אגב", "ריפתא"]) ∧
    (movable f b = false ↔ (f = false ∧ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases b <;> decide

end Talmud.DateStonesOnFestivalAndShabbat
