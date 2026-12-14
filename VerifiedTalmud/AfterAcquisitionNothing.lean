import VerifiedTalmud.Catalog
/-! 152b:7–8. The flag records that an act of acquisition was performed for the gift of a dying man. Count one version for each academy named. -/
namespace Talmud.AfterAcquisitionNothing
open Catalog

def paragraph7 : List String := ["צריכא", "דאי", "איתמר", "בהא", "בהא", "קאמר", "רב", "משום", "דקנו", "מיניה", "אבל", "בהא", "דלא", "קנו", "מיניה", "אימא", "מודה", "ליה", "לשמואל", "ואי", "איתמר", "בהא", "בהא", "קאמר", "שמואל", "אבל", "בהך", "אימא", "מודה", "ליה", "לרב", "צריכא"]
def paragraph8 : List String := ["בסורא", "מתנו", "הכי", "בפומבדיתא", "מתנו", "הכי", "אמר", "רב", "ירמיה", "בר", "אבא", "שלחו", "ליה", "מבי", "רב", "לשמואל", "ילמדנו", "רבינו", "שכיב", "מרע", "שכתב", "כל", "נכסיו", "לאחרים", "וקנו", "מידו", "מהו", "שלח", "להו", "אין", "אחר", "קנין", "כלום"]

def words : List String := paragraph7 ++ paragraph8
abbrev furtherActNeeded (acquired : Bool) := !acquired

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 5).take 2 = ["קאמר", "רב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 18).take 1 = ["לשמואל"]) else
  if p = «rav-yirmeyah-b-abba» then decide ((words.drop 40).take 3 = ["ירמיה", "בר", "אבא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yirmeyah-b-abba» = true ∧
     (words.drop 61).take 4 = ["אין", "אחר", "קנין", "כלום"]) ∧
    (furtherActNeeded a = false ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (s p : Nat) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yirmeyah-b-abba» = true ∧
     (words.drop 32).take 6 = ["בסורא", "מתנו", "הכי", "בפומבדיתא", "מתנו", "הכי"]) ∧
    (s = 1 → p = 1 → s + p = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.AfterAcquisitionNothing
