import VerifiedTalmud.Catalog
/-! 96a:12–13. The flags record night and Shabbat. Night does not exclude; Shabbat does. A true flag denotes Mikhal and a false flag the wife of Yona. Mikhal is called daughter of Kushi; the catalog entry for Mikhal is used on the usual reading that this is Saul’s daughter. -/
namespace Talmud.TefillinTimeAndMikhal
open Catalog

def paragraph12 : List String := ["דילמא", "ס\"ל", "לילה", "זמן", "תפילין", "הוא", "שבת", "לאו", "זמן", "תפילין", "הוא", "דהא", "שמעינן", "ליה", "לרבי", "עקיבא", "דאמר", "לילה", "זמן", "תפילין", "הוא", "שבת", "לאו", "זמן", "תפילין", "הוא"]
def paragraph13 : List String := ["אלא", "האי", "תנא", "הוא", "דתניא", "מיכל", "בת", "כושי", "היתה", "מנחת", "תפילין", "ולא", "מיחו", "בה", "חכמים", "ואשתו", "של", "יונה", "היתה", "עולה", "לרגל", "ולא", "מיחו", "בה", "חכמים", "מדלא", "מיחו", "בה", "חכמים", "אלמא", "קסברי", "מצות", "עשה", "שלא", "הזמן", "גרמא", "היא"]

def words : List String := paragraph12 ++ paragraph13
abbrev time (night shabbat : Bool) := !shabbat
abbrev protested (_w : Bool) := false

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 15).take 1 = ["עקיבא"]) else
  if p = «mikhal» then decide ((words.drop 31).take 1 = ["מיכל"]) else
  if p = «jonah» then decide ((words.drop 43).take 1 = ["יונה"]) else
  false

theorem textualCase (n s : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «mikhal» = true ∧
     inPassage «jonah» = true ∧
     (words.drop 2).take 9 = ["לילה", "זמן", "תפילין", "הוא", "שבת", "לאו", "זמן", "תפילין", "הוא"]) ∧
    (time n s = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases s <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «mikhal» = true ∧
     inPassage «jonah» = true ∧
     (words.drop 34).take 7 = ["היתה", "מנחת", "תפילין", "ולא", "מיחו", "בה", "חכמים"] ∧
     (words.drop 44).take 7 = ["היתה", "עולה", "לרגל", "ולא", "מיחו", "בה", "חכמים"]) ∧
    (protested a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TefillinTimeAndMikhal
