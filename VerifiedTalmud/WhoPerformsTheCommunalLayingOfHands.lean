import VerifiedTalmud.Catalog
/-! 92b:4–9. Distinguish Shimon’s obligation for the communal goats from the assignment of its performer. Leave Ravina unnumbered. Track only the referent of the inclusion. Shimon’s inward-blood formula serves as a mnemonic, and the analogy distinguishes known violations. -/
namespace Talmud.WhoPerformsTheCommunalLayingOfHands
open Catalog

def paragraph4 : List String := ["והכי", "קא", "אמר", "ליה", "ר'", "שמעון", "לר'", "יהודה", "שעירי", "עבודת", "כוכבים", "בעו", "סמיכה", "ואי", "שמיע", "לך", "דלא", "בעו", "סמיכה", "באהרן", "הוא", "דשמיע", "לך", "ומיעוטא", "מהחי", "הוא"]
def paragraph5 : List String := ["ורבי", "יהודה", "למה", "לי", "למעטינהו", "מקרא", "והא", "אמר", "רבינא", "גמירי", "שתי", "סמיכות", "בצבור", "גירסא", "בעלמא"]
def paragraph6 : List String := ["ורבי", "שמעון", "שעירי", "עבודת", "כוכבים", "דבעיא", "סמיכה", "מנלן"]
def paragraph7 : List String := ["נפקא", "לן", "מדתניא", "(ויקרא", "ד,", "כד)", "וסמך", "ידו", "על", "ראש", "השעיר", "לרבות", "שעיר", "נחשון", "לסמיכה", "דברי", "ר'", "יהודה", "ר'", "שמעון", "אומר", "לרבות", "שעירי", "עבודת", "כוכבים", "לסמיכה", "שהיה", "ר'", "שמעון", "אומר", "כל", "חטאת", "שנכנס", "דמה", "לפנים", "טעונה", "סמיכה"]
def paragraph8 : List String := ["למה", "לי", "למימרא", "שהיה", "סימנא", "בעלמא"]
def paragraph9 : List String := ["ואימא", "שעיר", "הנעשה", "בפנים", "דומיא", "דשעיר", "נשיא", "דמכפר", "על", "עבירות", "מצוה", "ידועה"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9
abbrev assigned (required aaron : Bool) := required && aaron
inductive Goat where | nahshon | idolatry deriving DecidableEq
open Goat
abbrev included (shimon : Bool) := if shimon then idolatry else nahshon

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 4).take 2 = ["ר'", "שמעון"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 6).take 2 = ["לר'", "יהודה"]) else
  if p = «aaron» then decide ((words.drop 19).take 1 = ["באהרן"]) else
  if p = «nachshon-ben-aminadav» then decide ((words.drop 62).take 1 = ["נחשון"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «aaron» = true ∧
     inPassage «nachshon-ben-aminadav» = true ∧
     (words.drop 8).take 5 = ["שעירי", "עבודת", "כוכבים", "בעו", "סמיכה"] ∧
     (words.drop 19).take 4 = ["באהרן", "הוא", "דשמיע", "לך"]) ∧
    (assigned true false = assigned false false ∧ assigned true true ≠ assigned true false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «aaron» = true ∧
     inPassage «nachshon-ben-aminadav» = true ∧
     (words.drop 60).take 7 = ["לרבות", "שעיר", "נחשון", "לסמיכה", "דברי", "ר'", "יהודה"] ∧
     (words.drop 70).take 5 = ["לרבות", "שעירי", "עבודת", "כוכבים", "לסמיכה"] ∧
     (words.drop 90).take 2 = ["סימנא", "בעלמא"] ∧
     (words.drop 99).take 5 = ["דמכפר", "על", "עבירות", "מצוה", "ידועה"]) ∧
    (included s ≠ included (!s) ∧ included true = idolatry ∧ included false = nahshon) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.WhoPerformsTheCommunalLayingOfHands
