import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 109a:4–5. The flags mark that the builders aimed to reach heaven and that they built in a valley (Genesis 11:2). If the aim was height, building in a valley makes no sense; the objection needs both. One faction wished to dwell above, one to worship idols, one to wage war; each is counted once, giving the three factions of the text. -/
namespace Talmud.ThreeFactionsOfTheTower
open Catalog

def paragraph4 : List String := ["דור", "הפלגה", "אין", "להם", "חלק", "לעולם", "הבא", "וכו':", "מאי", "עבוד", "אמרי", "דבי", "רבי", "שילא", "נבנה", "מגדל", "ונעלה", "לרקיע", "ונכה", "אותו", "בקרדומות", "כדי", "שיזובו", "מימיו", "מחכו", "עלה", "במערבא", "א\"כ", "ליבנו", "אחד", "בטורא"]
def paragraph5 : List String := ["(אלא)", "א\"ר", "ירמיה", "בר", "אלעזר", "נחלקו", "לג'", "כיתות", "אחת", "אומרת", "נעלה", "ונשב", "שם", "ואחת", "אומרת", "נעלה", "ונעבוד", "עבודת", "כוכבים", "ואחת", "אומרת", "נעלה", "ונעשה", "מלחמה", "זו", "שאומרת", "נעלה", "ונשב", "שם", "הפיצם", "ה'", "וזו", "שאומרת", "נעלה", "ונעשה", "מלחמה", "נעשו", "קופים", "ורוחות", "ושידים", "ולילין", "וזו", "שאומרת", "נעלה", "ונעבוד", "עבודת", "כוכבים", "(בראשית", "יא,", "ט)", "כי", "שם", "בלל", "ה'", "שפת", "כל", "הארץ"]

def words : List String := paragraph4 ++ paragraph5
abbrev westObjection (aimHeaven builtInValley : Bool) : Bool := aimHeaven && builtInValley
abbrev factions (dwell idols war : Nat) : Nat := dwell + idols + war

def inPassage (p : Person) : Bool :=
  if p = «rabbi-sheila» then decide ((words.drop 11).take 3 = ["דבי", "רבי", "שילא"]) else
  if p = «rebbi-jeremiah-b-eleazar» then decide ((words.drop 33).take 3 = ["ירמיה", "בר", "אלעזר"]) else
  false

theorem textualCase (a v : Bool) :
    (inPassage «rabbi-sheila» = true ∧
     inPassage «rebbi-jeremiah-b-eleazar» = true ∧
     (words.drop 24).take 3 = ["מחכו", "עלה", "במערבא"]) ∧
    (westObjection a v = true ↔ a = true ∧ v = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases v <;> decide

theorem consequence (a b c : Nat) :
    (inPassage «rabbi-sheila» = true ∧
     inPassage «rebbi-jeremiah-b-eleazar» = true ∧
     (words.drop 38).take 6 = ["כיתות", "אחת", "אומרת", "נעלה", "ונשב", "שם"]) ∧
    (a = 1 → b = 1 → c = 1 → factions a b c = 3) := by
  refine ⟨by decide, ?_⟩
  unfold factions
  omega

end Talmud.ThreeFactionsOfTheTower
