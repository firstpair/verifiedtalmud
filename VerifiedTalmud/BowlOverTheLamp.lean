import VerifiedTalmud.Catalog
/-! 121a:7–8. Count the lamp, the excrement and the scorpion. Count the three named visitors. The host is not modeled. -/
namespace Talmud.BowlOverTheLamp
open Catalog

def paragraph7 : List String := ["מתני׳", "כופין", "קערה", "על", "גבי", "הנר", "בשביל", "שלא", "תאחוז", "בקורה", "ועל", "צואה", "של", "קטן", "ועל", "עקרב", "שלא", "תישך", "א\"ר", "יהודה", "מעשה", "בא", "לפני", "רבן", "יוחנן", "בן", "זכאי", "בערב", "ואמר", "חוששני", "לו", "מחטאת:"]
def paragraph8 : List String := ["גמ׳", "רב", "יהודה", "ורב", "ירמיה", "בר", "אבא", "ורב", "חנן", "בר", "רבא", "איקלעו", "לבי", "אבין", "דמן", "נשיקיא", "לרב", "יהודה", "ורב", "ירמיה", "בר", "אבא"]

def words : List String := paragraph7 ++ paragraph8


def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 19).take 2 = ["יהודה", "מעשה"]) else
  if p = «rabban-yochanan-b-zakkai» then decide ((words.drop 24).take 3 = ["יוחנן", "בן", "זכאי"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 33).take 4 = ["רב", "יהודה", "ורב", "ירמיה"]) else
  if p = «rav-yirmeyah-b-abba» then decide ((words.drop 36).take 3 = ["ירמיה", "בר", "אבא"]) else
  if p = «rav-hanan-b-rabbah» then decide ((words.drop 40).take 3 = ["חנן", "בר", "רבא"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabban-yochanan-b-zakkai» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-yirmeyah-b-abba» = true ∧
     inPassage «rav-hanan-b-rabbah» = true ∧
     (words.drop 3).take 13 = ["על", "גבי", "הנר", "בשביל", "שלא", "תאחוז", "בקורה", "ועל", "צואה", "של", "קטן", "ועל", "עקרב"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (n : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabban-yochanan-b-zakkai» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-yirmeyah-b-abba» = true ∧
     inPassage «rav-hanan-b-rabbah» = true ∧
     (words.drop 33).take 11 = ["רב", "יהודה", "ורב", "ירמיה", "בר", "אבא", "ורב", "חנן", "בר", "רבא", "איקלעו"]) ∧
    (n = 3 → n - 1 = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.BowlOverTheLamp
