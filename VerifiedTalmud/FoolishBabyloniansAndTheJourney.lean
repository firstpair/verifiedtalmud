import VerifiedTalmud.Catalog
/-! 60b:13–15. The first flag marks the time the camp sets out, the second offerings of the most sacred order. Rabbi Yirmeya reconciles the baraitot: offerings of the most sacred order are disqualified when the Tabernacle is taken down. The flags are as before. Offerings of lesser sanctity may be eaten in both places, at the camp and on the journey. Ravina’s alternative reconciliation, which applies both baraitot to lesser offerings, is not modeled. -/
namespace Talmud.FoolishBabyloniansAndTheJourney
open Catalog

def paragraph13 : List String := ["כי", "סליק", "רבין", "אמרה", "לשמעתא", "קמיה", "דרבי", "ירמיה", "אמר", "בבלאי", "טפשאי", "אמטול", "דיתבי", "בארעא", "חשוכא", "אמרי", "שמעתא", "דמחשכא", "לא", "שמיע", "להו", "הא", "דתניא", "בשעת", "סילוק", "מסעות", "קדשים", "נפסלין", "וזבים", "ומצורעים", "משתלחים", "חוץ", "למחיצה"]
def paragraph14 : List String := ["ותניא", "אידך", "בשני", "מקומות", "קדשים", "נאכלים", "מאי", "לאו", "הא", "בקדשי", "קדשים", "הא", "בקדשים", "קלים"]
def paragraph15 : List String := ["אמר", "רבינא", "אידי", "ואידי", "בקדשים", "קלים", "ולא", "קשיא"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev disqualifiedOnJourney (traveling mostSacred : Bool) : Bool := traveling && mostSacred

def inPassage (p : Person) : Bool :=
  if p = «ravin» then decide ((words.drop 1).take 2 = ["סליק", "רבין"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 6).take 2 = ["דרבי", "ירמיה"]) else
  if p = «ravina-(i)» then decide ((words.drop 47).take 2 = ["אמר", "רבינא"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «ravin» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 23).take 5 = ["בשעת", "סילוק", "מסעות", "קדשים", "נפסלין"]) ∧
    (disqualifiedOnJourney true m = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (t : Bool) :
    (inPassage «ravin» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 41).take 6 = ["הא", "בקדשי", "קדשים", "הא", "בקדשים", "קלים"]) ∧
    (disqualifiedOnJourney t false = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.FoolishBabyloniansAndTheJourney
