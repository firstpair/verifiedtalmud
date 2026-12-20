import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 13a:14, 13a:17. The objection still assumes collection from free assets. Shmuel’s account of Rabbi Meir removes that possibility as well. Record only the two channels of enforcing the document. Rabbi Natan bar Oshaya’s example gives the sheet a use apart from collection. The next line takes this borrower to deny the entire transaction. Such a denial also disclaims the sheet as his loan document. -/
namespace Talmud.TheNoteAsEvidenceOrPaper
open Catalog

def paragraph14 : List String := ["אי", "הכי", "כי", "אין", "בהן", "אחריות", "נכסים", "אמאי", "יחזיר", "נהי", "דלא", "גבי", "מן", "משעבדי", "מבני", "חרי", "מגבי", "גבי"]
def paragraph17 : List String := ["ונהדריה", "להו", "ללוה", "לצור", "על", "פי", "צלוחיתו", "של", "לוה", "לוה", "הוא"]
def context13ap15 : List String := ["שמואל", "לטעמיה", "דאמר", "שמואל", "אומר", "היה", "רבי", "מאיר", "שטר", "חוב", "שאין", "בו", "אחריות", "נכסים", "אין", "גובה", "לא", "ממשעבדי", "ולא", "מבני", "חרי"]
def context13ap16 : List String := ["וכי", "מאחר", "שאינו", "גובה", "אמאי", "יחזיר", "אמר", "רבי", "נתן", "בר", "אושעיא", "לצור", "על", "פי", "צלוחיתו", "של", "מלוה"]
def context13bp1 : List String := ["דאמר", "לא", "היו", "דברים", "מעולם"]
def words : List String := paragraph14 ++ paragraph17

def exposure (collectFree collectEncumbered : Bool) := collectFree || collectEncumbered
def claimsSheet (deniesEver : Bool) := !deniesEver

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((context13ap15.drop 2).take 2 = ["דאמר", "שמואל"]) else
  if p = «rabbi-meir» then decide ((context13ap15.drop 4).take 4 = ["אומר", "היה", "רבי", "מאיר"]) else
  if p = «rav-natan-b-oshaya» then decide ((context13ap16.drop 6).take 5 = ["אמר", "רבי", "נתן", "בר", "אושעיא"]) else
  false

theorem freeAssets (free : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-meir» = true ∧
     (context13ap15.drop 14).take 7 = ["אין", "גובה", "לא", "ממשעבדי", "ולא", "מבני", "חרי"] ∧
     (words.drop 9).take 9 = ["נהי", "דלא", "גבי", "מן", "משעבדי", "מבני", "חרי", "מגבי", "גבי"]) ∧
    ((exposure free false = false ↔ free = false) ∧ exposure false false = false ∧ exposure true false = true) := by
  refine ⟨by decide, ?_⟩
  cases free <;> decide

theorem stopper (denies : Bool) :
    (inPassage «rav-natan-b-oshaya» = true ∧
     (context13bp1.drop 0).take 5 = ["דאמר", "לא", "היו", "דברים", "מעולם"] ∧
     (words.drop 21).take 8 = ["לצור", "על", "פי", "צלוחיתו", "של", "לוה", "לוה", "הוא"]) ∧
    ((claimsSheet denies = false ↔ denies = true) ∧ claimsSheet true ≠ claimsSheet false) := by
  refine ⟨by decide, ?_⟩
  cases denies <;> decide

end Talmud.TheNoteAsEvidenceOrPaper
