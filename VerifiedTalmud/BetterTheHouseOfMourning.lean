import VerifiedTalmud.Catalog
/-! 72a:1–2. The flags mark barring her from a house of feasting and from a house of mourning. Either shuts her out: tomorrow she dies and none will eulogize her. Count the one who eulogizes, buries, lifts the bier, escorts and carries, once each; each will have the same done for him. -/
namespace Talmud.BetterTheHouseOfMourning
open Catalog

def paragraph1 : List String := ["איכא", "נועל", "בפניה", "אלא", "לבית", "האבל", "מאי", "נועל", "בפניה", "איכא", "תנא", "למחר", "היא", "מתה", "ואין", "כל", "בריה", "סופדה", "ואיכא", "דאמרי", "אין", "כל", "בריה", "סופנה"]
def paragraph2 : List String := ["תניא", "היה", "ר'", "מאיר", "אומר", "מאי", "דכתיב", "(קהלת", "ז,", "ב)", "טוב", "ללכת", "אל", "בית", "אבל", "מלכת", "אל", "בית", "משתה", "באשר", "הוא", "סוף", "כל", "האדם", "והחי", "יתן", "אל", "לבו", "מאי", "והחי", "יתן", "אל", "לבו", "דברים", "של", "מיתה", "דספד", "יספדוניה", "דקבר", "יקברוניה", "דידל", "ידלוניה", "דלואי", "ילווניה", "דטען", "יטענוניה:"]

def words : List String := paragraph1 ++ paragraph2
abbrev lockedOut (forbidsFeast forbidsMourning : Bool) := forbidsFeast || forbidsMourning
abbrev returns (eulogy burial raising escort bearing : Nat) : Nat := eulogy + burial + raising + escort + bearing

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 25).take 4 = ["היה", "ר'", "מאיר", "אומר"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 11).take 7 = ["למחר", "היא", "מתה", "ואין", "כל", "בריה", "סופדה"]) ∧
    (lockedOut false m = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (e b r s c : Nat) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 60).take 8 = ["דספד", "יספדוניה", "דקבר", "יקברוניה", "דידל", "ידלוניה", "דלואי", "ילווניה"]) ∧
    (e = 1 → b = 1 → r = 1 → s = 1 → c = 1 → returns e b r s c = 5) := by
  refine ⟨by decide, ?_⟩
  unfold returns
  omega

end Talmud.BetterTheHouseOfMourning
