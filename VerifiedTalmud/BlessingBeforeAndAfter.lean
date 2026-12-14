import VerifiedTalmud.Catalog
/-! 21a:3–5. The first flag marks the meal rather than Torah study, and the second the blessing after rather than before. The flags are the same. He derives exactly the two blessings without their own verse. -/
namespace Talmud.BlessingBeforeAndAfter
open Catalog

def paragraph3 : List String := ["אמר", "רב", "יהודה", "מנין", "לברכת", "המזון", "לאחריה", "מן", "התורה", "שנאמר", "(דברים", "ח,", "י)", "ואכלת", "ושבעת", "וברכת"]
def paragraph4 : List String := ["מנין", "לברכת", "התורה", "לפניה", "מן", "התורה", "שנאמר", "(דברים", "לב,", "ג)", "כי", "שם", "ה'", "אקרא", "הבו", "גדל", "לאלהינו"]
def paragraph5 : List String := ["אמר", "ר'", "יוחנן", "למדנו", "ברכת", "התורה", "לאחריה", "מן", "ברכת", "המזון", "מקל", "וחומר", "וברכת", "המזון", "לפניה", "מן", "ברכת", "התורה", "מקל", "וחומר", "ברכת", "התורה", "לאחריה", "מן", "ברכת", "המזון", "מקל", "וחומר", "ומה", "מזון", "שאין", "טעון", "לפניו", "טעון", "לאחריו", "תורה", "שטעונה", "לפניה", "אינו", "דין", "שטעונה", "לאחריה", "וברכת", "המזון", "לפניה", "מן", "ברכת", "התורה", "מק\"ו", "ומה", "תורה", "שאין", "טעונה", "לאחריה", "טעונה", "לפניה", "מזון", "שהוא", "טעון", "לאחריו", "אינו", "דין", "שיהא", "טעון", "לפניו"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev explicitVerse (meal after : Bool) := (meal && after) || (!meal && !after)

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 2).take 1 = ["יהודה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 35).take 1 = ["יוחנן"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 3).take 6 = ["מנין", "לברכת", "המזון", "לאחריה", "מן", "התורה"]) ∧
    (explicitVerse true a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (m a : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 36).take 9 = ["למדנו", "ברכת", "התורה", "לאחריה", "מן", "ברכת", "המזון", "מקל", "וחומר"]) ∧
    (explicitVerse m a = false ↔ m ≠ a) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases a <;> decide

end Talmud.BlessingBeforeAndAfter
