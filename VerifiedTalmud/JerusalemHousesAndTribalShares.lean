import VerifiedTalmud.Catalog
/-! 26a:9–11. The first flag marks the view that Jerusalem was apportioned to the tribes, the second a sacred site; the first tanna holds it was not apportioned, so no house there is “your possession”. Rabbi Yehuda holds Jerusalem was apportioned to the tribes, so every house except a sacred site (Temple, synagogue, study hall, as the baraita is emended) is susceptible. -/
namespace Talmud.JerusalemHousesAndTribalShares
open Catalog

def paragraph9 : List String := ["מיתיבי", "(ויקרא", "יד,", "לד)", "בבית", "ארץ", "אחוזתכם", "אחוזתכם", "מיטמא", "בנגעים", "ואין", "ירושלים", "מיטמא", "בנגעים", "אמר", "רבי", "יהודה", "אני", "לא", "שמעתי", "אלא", "מקום", "מקדש", "בלבד"]
def paragraph10 : List String := ["הא", "בתי", "כנסיות", "ובתי", "מדרשות", "מיטמאין", "אמאי", "הא", "דכרכין", "הוו", "אימא", "א\"ר", "יהודה", "אני", "לא", "שמעתי", "אלא", "מקום", "מקודש", "בלבד"]
def paragraph11 : List String := ["במאי", "קמיפלגי", "ת\"ק", "סבר", "לא", "נתחלקה", "ירושלים", "לשבטים", "ורבי", "יהודה", "סבר", "נתחלקה", "ירושלים", "לשבטים"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev leprosySusceptible (jerusalemDivided sacredSite : Bool) := jerusalemDivided && !sacredSite

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 14).take 4 = ["אמר", "רבי", "יהודה", "אני"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 7).take 7 = ["אחוזתכם", "מיטמא", "בנגעים", "ואין", "ירושלים", "מיטמא", "בנגעים"]) ∧
    (leprosySusceptible false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 52).take 6 = ["ורבי", "יהודה", "סבר", "נתחלקה", "ירושלים", "לשבטים"]) ∧
    (leprosySusceptible true s = !s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.JerusalemHousesAndTribalShares
