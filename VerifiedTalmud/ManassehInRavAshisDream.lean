import VerifiedTalmud.Catalog
/-! 102b:2–4. The flags mark the well-baked part and any other part. Manasseh tells Rav Ashi to begin where the crust is baked. The flags mark that Rav Ashi had lived then and the force of the desire. Had he been there, Manasseh says, he too would have lifted his hem and run after him. -/
namespace Talmud.ManassehInRavAshisDream
open Catalog

def paragraph2 : List String := ["רב", "אשי", "אוקי", "אשלשה", "מלכים", "אמר", "למחר", "נפתח", "בחברין", "אתא", "מנשה", "איתחזי", "ליה", "בחלמיה", "אמר", "חברך", "וחבירי", "דאבוך", "קרית", "לן"]
def paragraph3 : List String := ["מהיכא", "בעית", "למישרא", "המוציא", "אמר", "ליה", "לא", "ידענא", "א\"ל", "מהיכא", "דבעית", "למישרא", "המוציא", "לא", "גמירת", "וחברך", "קרית", "לן", "א\"ל", "אגמריה", "לי", "ולמחר", "דרישנא", "ליה", "משמך", "בפירקא", "א\"ל", "מהיכא", "דקרים", "בישולא"]
def paragraph4 : List String := ["א\"ל", "מאחר", "דחכימתו", "כולי", "האי", "מאי", "טעמא", "קא", "פלחיתו", "לעבודת", "כוכבים", "א\"ל", "אי", "הות", "התם", "הות", "נקיטנא", "בשיפולי", "גלימא", "ורהטת", "אבתראי", "למחר", "אמר", "להו", "לרבנן", "נפתח", "ברבוותא"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev cutFrom (wellBaked otherPart : Bool) : Bool := wellBaked
abbrev wouldFollow (thereThen desire : Bool) : Bool := thereThen && desire

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 3 = ["רב", "אשי", "אוקי"]) else
  if p = «menasseh-(king-of-judah)» then decide ((words.drop 9).take 2 = ["אתא", "מנשה"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «menasseh-(king-of-judah)» = true ∧
     (words.drop 47).take 3 = ["מהיכא", "דקרים", "בישולא"]) ∧
    (cutFrom true o = true ∧ cutFrom false o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (d : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «menasseh-(king-of-judah)» = true ∧
     (words.drop 62).take 9 = ["אי", "הות", "התם", "הות", "נקיטנא", "בשיפולי", "גלימא", "ורהטת", "אבתראי"]) ∧
    (wouldFollow true true = true ∧ wouldFollow false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.ManassehInRavAshisDream
