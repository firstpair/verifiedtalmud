import VerifiedTalmud.Catalog
/-! 30a:8. None lapsed, so the count is unchanged. The flag marks cold and snares, the stated exception. -/
namespace Talmud.FourDeathsNotAnnulled
open Catalog

def words : List String := ["וצינים", "פחים", "בידי", "שמים", "נינהו", "והתניא", "הכל", "בידי", "שמים", "חוץ", "מצינים", "פחים", "שנאמר", "(משלי", "כב,", "ה)", "צינים", "פחים", "בדרך", "עיקש", "שומר", "נפשו", "ירחק", "מהם", "ותו", "אריא", "וגנבי", "בידי", "אדם", "נינהו", "והאמר", "רב", "יוסף", "וכן", "תני", "רבי", "חייא", "מיום", "שחרב", "בית", "המקדש", "אף", "על", "פי", "שבטלו", "סנהדרין", "ארבע", "מיתות", "לא", "בטלו", "לא", "בטלו", "הא", "בטלו", "להו", "אלא"]

abbrev heaven (coldOrSnares : Bool) := !coldOrSnares

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 32).take 1 = ["יוסף"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 36).take 1 = ["חייא"]) else
  false

theorem textualCase (n c : Nat) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 46).take 4 = ["ארבע", "מיתות", "לא", "בטלו"]) ∧
    (n = 4 → c = 0 → n - c = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (c : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 6).take 6 = ["הכל", "בידי", "שמים", "חוץ", "מצינים", "פחים"]) ∧
    (heaven c = false ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.FourDeathsNotAnnulled
