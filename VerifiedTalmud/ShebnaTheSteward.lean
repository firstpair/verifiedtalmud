import VerifiedTalmud.Catalog
/-! 26b:1–2. He claimed a camp that turned back, so they said he was mocking them, pierced his heels and tied him to their horses’ tails. The first flag marks the word “sokhen” used of Shebna, the second “sokhenet” used of Abishag. The shared word links them. Rabbi Elazar is taken to be the Amora Rabbi Elazar ben Pedat. -/
namespace Talmud.ShebnaTheSteward
open Catalog

def paragraph1 : List String := ["אמרו", "ליה", "משירייתך", "היכא", "אמר", "הדרו", "בי", "אמרו", "ליה", "אם", "כן", "אחוכי", "קא", "מחייכת", "בן", "נקבוהו", "בעקביו", "ותלאוהו", "בזנבי", "סוסיהם", "והיו", "מגררין", "אותו", "על", "הקוצים", "ועל", "הברקנין"]
def paragraph2 : List String := ["אמר", "רבי", "אלעזר", "שבנא", "בעל", "הנאה", "היה", "כתיב", "הכא", "(ישעיהו", "כב,", "טו)", "לך", "בא", "אל", "הסוכן", "הזה", "וכתיב", "התם", "(מלכים", "א", "א,", "ב)", "ותהי", "לו", "סוכנת"]

def words : List String := paragraph1 ++ paragraph2
abbrev mocking (claimedCamp campPresent : Bool) : Bool := claimedCamp && !campPresent
abbrev sokhenLink (sokhen sokhenet : Bool) : Bool := sokhen && sokhenet

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 29).take 1 = ["אלעזר"]) else
  if p = «shevna» then decide ((words.drop 30).take 1 = ["שבנא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «shevna» = true ∧
     (words.drop 15).take 5 = ["נקבוהו", "בעקביו", "ותלאוהו", "בזנבי", "סוסיהם"]) ∧
    (mocking true false = true ∧ mocking true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «shevna» = true ∧
     (words.drop 30).take 4 = ["שבנא", "בעל", "הנאה", "היה"]) ∧
    (sokhenLink a b = true ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ShebnaTheSteward
