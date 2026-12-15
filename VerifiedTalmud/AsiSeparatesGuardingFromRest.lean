import VerifiedTalmud.Catalog
/-! 79a:8–9. Rabbi Asi reports Rabbi Yoḥanan’s case of projecting lower partitions. Zeira asks if it needs Rabbi Yehuda HaNasi’s treatment of airspace as rest. Both readings give acquisition in the guarded case. For the stated partition arrangement it is guarding that matters. The disputed Shabbat rule changes neither outcome. -/
namespace Talmud.AsiSeparatesGuardingFromRest
open Catalog

def paragraph8 : List String := ["וכן", "אמר", "ר'", "אסי", "א\"ר", "יוחנן", "כגון", "שהיו", "מחיצות", "התחתונות", "עודפות", "על", "העליונות", "א\"ל", "רבי", "זירא", "לר'", "אסי", "כמאן", "כרבי", "דאמר", "קלוטה", "כמי", "שהונחה", "דמיא"]
def paragraph9 : List String := ["א\"ל", "אפילו", "תימא", "רבנן", "עד", "כאן", "לא", "פליגי", "רבנן", "עליה", "דרבי", "אלא", "לענין", "שבת", "אבל", "הכא", "משום", "אינטורי", "הוא", "והא", "קא", "מינטר:"]

def words : List String := paragraph8 ++ paragraph9
abbrev acquired (extended guarded : Bool) (_airCountsAsRest : Bool) := extended && guarded

def inPassage (p : Person) : Bool :=
  if p = «rabbi-assi» then decide ((words.drop 2).take 2 = ["ר'", "אסי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 1 = ["יוחנן"]) else
  if p = «rav-zera» then decide ((words.drop 14).take 2 = ["רבי", "זירא"]) else
  if p = «rabi» then decide ((words.drop 19).take 1 = ["כרבי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 8).take 5 = ["מחיצות", "התחתונות", "עודפות", "על", "העליונות"] ∧
     (words.drop 19).take 6 = ["כרבי", "דאמר", "קלוטה", "כמי", "שהונחה", "דמיא"]) ∧
    (acquired true true true = true ∧ acquired true true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (g r : Bool) :
    (inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 36).take 11 = ["אלא", "לענין", "שבת", "אבל", "הכא", "משום", "אינטורי", "הוא", "והא", "קא", "מינטר:"]) ∧
    (acquired true g r = g ∧ acquired true g true = acquired true g false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases r <;> decide

end Talmud.AsiSeparatesGuardingFromRest
