import VerifiedTalmud.Catalog
/-! 23a:10–11. Value is counted in perutot. Notar is taken as worth less than a peruta. That piece is not notar and is worth a peruta. -/
namespace Talmud.NotarWorthLessThanPeruta
open Catalog

def paragraph10 : List String := ["חתיכת", "חלב", "וחתיכת", "קדש", "[כו']", "חתיכת", "חלב", "וחתיכת", "חלב", "קודש", "כו'", "חתיכת", "חלב", "וחתיכת", "חלב", "נותר", "כו':", "א\"ל", "רבא", "לרב", "נחמן", "וליתי", "נמי", "אשם", "ודאי", "דנותר", "דקדש", "הוא", "אמר", "ליה", "דלית", "ביה", "שוה", "פרוטה"]
def paragraph11 : List String := ["והא", "מעיקרא", "דאית", "ביה", "שוה", "פרוטה", "עסקינן", "דקתני", "אשם", "ודאי", "אמר", "ליה", "ההיא", "חתיכה", "דלא", "נותר", "היא", "שויא", "פרוטה"]

def words : List String := paragraph10 ++ paragraph11
abbrev worth (notar : Bool) : Nat := if notar then 0 else 1
abbrev certainGuilt (consecrated : Bool) (perutot : Nat) : Bool := consecrated && decide (perutot ≥ 1)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 18).take 1 = ["רבא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 20).take 1 = ["נחמן"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 21).take 13 = ["וליתי", "נמי", "אשם", "ודאי", "דנותר", "דקדש", "הוא", "אמר", "ליה", "דלית", "ביה", "שוה", "פרוטה"]) ∧
    (certainGuilt true (worth true) = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 46).take 7 = ["ההיא", "חתיכה", "דלא", "נותר", "היא", "שויא", "פרוטה"]) ∧
    (certainGuilt true (worth false) = true ∧ certainGuilt false (worth false) = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NotarWorthLessThanPeruta
