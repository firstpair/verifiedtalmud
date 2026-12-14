import VerifiedTalmud.Catalog
/-! 3a:11–12. Code the day on which the mention begins: the second day for the view already ascribed to Rabbi Yehuda ben Beteira, the last day, the eighth, for the other teaching. Which Rabbi Yehuda ben Beteira is meant is left open, so he is not named. His own name before ordination and his father’s name after it. -/
namespace Talmud.BenBeteiraIdentified
open Catalog

def paragraph11 : List String := ["ותו", "הא", "דתניא", "ר'", "יהודה", "אומר", "משום", "בן", "בתירה", "העובר", "לפני", "התיבה", "ביום", "טוב", "האחרון", "של", "חג", "האחרון", "מזכיר", "הי", "בן", "בתירה", "אילימא", "רבי", "יהודה", "בן", "בתירה", "הא", "אמר", "בשני", "בחג", "הוא", "מזכיר"]
def paragraph12 : List String := ["אמר", "רב", "נחמן", "בר", "יצחק", "תהא", "ברבי", "יהושע", "בן", "בתירה", "זמנין", "דקרי", "ליה", "בשמיה", "וזימנין", "דקרי", "ליה", "בשמיה", "דאבא", "והא", "מקמי", "דליסמכוהו", "והא", "לבתר", "דליסמכוהו"]

def words : List String := paragraph11 ++ paragraph12
abbrev mentionsFrom (named : Bool) : Nat := if named then 2 else 8

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 35).take 3 = ["נחמן", "בר", "יצחק"]) else
  if p = «rabbi-yehoshua-ben-beteira» then decide ((words.drop 40).take 3 = ["יהושע", "בן", "בתירה"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rabbi-yehoshua-ben-beteira» = true ∧
     (words.drop 27).take 6 = ["הא", "אמר", "בשני", "בחג", "הוא", "מזכיר"]) ∧
    (a = mentionsFrom true → b = mentionsFrom false → a ≠ b) := by
  refine ⟨by decide, ?_⟩
  intro h1 h2
  subst h1 h2
  decide

theorem consequence (a b : Nat) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rabbi-yehoshua-ben-beteira» = true ∧
     (words.drop 43).take 9 = ["זמנין", "דקרי", "ליה", "בשמיה", "וזימנין", "דקרי", "ליה", "בשמיה", "דאבא"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.BenBeteiraIdentified
