import VerifiedTalmud.Catalog
/-! 75b:14–15. The flags mark a metal vessel and one that can be remade when broken. Marda is neither. Rabbi Ya’akov, who told him in Rabbi Yoḥanan’s name, is not linked: the name has many bearers. Broken glass can be remade, like metal, so it needs immersion; Rav Aḥa and Ravina, who dispute glazed earthenware, have several catalog bearers and are not linked. -/
namespace Talmud.MardaVesselNeedsNoImmersion
open Catalog

def paragraph14 : List String := ["רב", "יצחק", "בר", "יוסף", "זבן", "מנא", "דמרדא", "מעובד", "כוכבים", "סבר", "להטבילה", "א\"ל", "ההוא", "מרבנן", "ורבי", "יעקב", "שמיה", "לדידי", "מפרשא", "לי", "מיניה", "דרבי", "יוחנן", "כלי", "מתכות", "אמורין", "בפרשה"]
def paragraph15 : List String := ["אמר", "רב", "אשי", "הני", "כלי", "זכוכית", "הואיל", "וכי", "נשתברו", "יש", "להן", "תקנה", "ככלי", "מתכות", "דמו", "קוניא", "פליגי", "בה", "רב", "אחא", "ורבינא", "חד", "אמר", "כתחלתו", "וחד", "אמר", "כסופו", "והלכתא", "כסופו"]

def words : List String := paragraph14 ++ paragraph15
abbrev needsImmersion (metal remeltable : Bool) : Bool := metal || remeltable

def inPassage (p : Person) : Bool :=
  if p = «rav-yitzhak-b-yosef» then decide ((words.drop 0).take 5 = ["רב", "יצחק", "בר", "יוסף", "זבן"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 20).take 3 = ["מיניה", "דרבי", "יוחנן"]) else
  if p = «rav-ashi» then decide ((words.drop 27).take 4 = ["אמר", "רב", "אשי", "הני"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-yitzhak-b-yosef» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 23).take 4 = ["כלי", "מתכות", "אמורין", "בפרשה"]) ∧
    (needsImmersion false r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (m r : Bool) :
    (inPassage «rav-yitzhak-b-yosef» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 33).take 9 = ["הואיל", "וכי", "נשתברו", "יש", "להן", "תקנה", "ככלי", "מתכות", "דמו"]) ∧
    (needsImmersion m r = true ↔ m = true ∨ r = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases r <;> decide

end Talmud.MardaVesselNeedsNoImmersion
