import VerifiedTalmud.Catalog
/-! 30b:12–13. The school of Rabbi Yishmael reject pushing a stone after the fallen, because the verse says he shall have redemption. Abaye, who cites this, is not named in these lines. One speaks of many years remaining and the other of few. They describe different cases, so exactly one applies to a given sale. -/
namespace Talmud.SoldToIdolatryStillRedeemed
open Catalog

def paragraph12 : List String := ["א\"ל", "הא", "אהדריה", "קרא", "ותנא", "דבי", "רבי", "ישמעאל", "הואיל", "והלך", "ומכר", "עצמו", "לעבודת", "כוכבים", "אידחה", "אבן", "אחר", "הנופל", "ת\"ל", "((ויקרא", "כה,", "לב)", "גאולת", "עולם", "תהיה", "לו", "וביובל", "יצא)", "אימא", "גאולה", "תהיה", "לו", "דלא", "ליטמע", "בעובדי", "כוכבים", "ולעולם", "לענין", "פדיונו", "נחמיר"]
def paragraph13 : List String := ["אמר", "רב", "נחמן", "בר", "יצחק", "כתיב", "(ויקרא", "כה,", "נא)", "אם", "עוד", "רבות", "בשנים", "וכתיב", "(ויקרא", "כה,", "נב)", "אם", "מעט", "נשאר", "בשנים"]

def words : List String := paragraph12 ++ paragraph13
abbrev redeemed (soldToIdolatry verseRestores : Bool) := !soldToIdolatry || verseRestores
abbrev distinctCases (manyYears fewYears : Bool) := manyYears != fewYears

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 41).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 8).take 10 = ["הואיל", "והלך", "ומכר", "עצמו", "לעבודת", "כוכבים", "אידחה", "אבן", "אחר", "הנופל"]) ∧
    (redeemed true v = true ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (m f : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 49).take 4 = ["אם", "עוד", "רבות", "בשנים"] ∧
     (words.drop 57).take 4 = ["אם", "מעט", "נשאר", "בשנים"]) ∧
    (distinctCases m f = true ↔ m ≠ f) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases f <;> decide

end Talmud.SoldToIdolatryStillRedeemed
