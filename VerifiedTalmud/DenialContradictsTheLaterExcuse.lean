import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 12b:1–3. Witnesses say he ate sacred food while impure and he answers that he was never impure; a later excuse would contradict that denial. Flags: an excuse offered; it contradicts his denial. Saying so contradicts his first statement that he was not impure; only an excuse consistent with his words would be believed. -/
namespace Talmud.DenialContradictsTheLaterExcuse
open Catalog

def paragraph1 : List String := ["בטומאה", "ישנה", "מאי", "שנא", "חלבין", "וביאת", "מקדש", "דמודו", "ליה", "דאם", "רצה", "יאמר", "מזיד", "הייתי", "טומאה", "ישנה", "נמי", "מתרץ", "דיבוריה", "דאם", "רצה", "יאמר", "לא", "עמדתי", "בטומאתי", "אלא", "טבלתי"]
def paragraph2 : List String := ["אמר", "רבינא", "לעולם", "בטומאה", "ישנה", "וכגון", "דאמרי", "ליה", "עדים", "אכלת", "קדשים", "בטומאת", "הגוף", "והוא", "אמר", "להון", "לא", "נטמאתי", "דהכא", "לא", "מתריץ", "דיבוריה", "דליכא", "למימר", "לא", "עמדתי", "בטומאה", "אבל", "טבלתי"]
def paragraph3 : List String := ["מאי", "אמר", "להון", "טבלתי", "ואכלתי", "כי", "אמר", "להון", "הכי", "איתכחש", "ליה", "דבוריה", "קמא", "מיהא", "בטומאת", "מגעו"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev believed (excuse contradictsDenial : Bool) := excuse && !contradictsDenial

def inPassage (p : Person) : Bool :=
  if p = «ravina-unspecified» then decide ((words.drop 27).take 2 = ["אמר", "רבינא"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «ravina-unspecified» = true ∧
     (words.drop 27).take 5 = ["אמר", "רבינא", "לעולם", "בטומאה", "ישנה"]) ∧
    (believed e true = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (c : Bool) :
    (inPassage «ravina-unspecified» = true ∧
     (words.drop 61).take 8 = ["כי", "אמר", "להון", "הכי", "איתכחש", "ליה", "דבוריה", "קמא"]) ∧
    (believed true c = !c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.DenialContradictsTheLaterExcuse
