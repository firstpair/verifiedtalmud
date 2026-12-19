import VerifiedTalmud.Catalog
/-! 40a:8–9. Mitzva shave. Nazirite, leper, Levites. -/
namespace Talmud.ThreeShaveAsMitzva
open Catalog

def paragraph8 : List String := ["תנן", "התם", "שלשה", "מגלחין", "ותגלחתן", "מצוה", "נזיר", "ומצורע", "ולוים", "וכולן", "שגילחו", "שלא", "בתער", "או", "ששיירו", "שתי", "שערות", "לא", "עשו", "ולא", "כלום"]
def paragraph9 : List String := ["אמר", "מר", "שלשה", "מגלחין", "ותגלחתן", "מצוה", "פשיטא", "מ\"ד", "משום", "עבורי", "שער", "הוא", "ואפילו", "סך", "נשא", "קמ\"ל", "דלא"]

def words : List String := paragraph8 ++ paragraph9
abbrev count4800 : Nat := 3

theorem textualCase  :
    ((words.drop 2).take 4 = ["שלשה", "מגלחין", "ותגלחתן", "מצוה"]) ∧
    (count4800 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 3 = ["נזיר", "ומצורע", "ולוים"]) ∧
    (count4800 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeShaveAsMitzva
