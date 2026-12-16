import VerifiedTalmud.Catalog
/-! 92a:7–9. Rabbi Shimon requires ownership. The reply counts the priest among those who benefit from atonement. Rabbi Yirmeya relates the dispute to earlier positions. The closing repetition includes Levites separately from priests and Israelites. -/
namespace Talmud.TheScapegoatAndPriestlyOwnership
open Catalog

def paragraph7 : List String := ["אמר", "לו", "רבי", "שמעון", "והלא", "אין", "סמיכה", "אלא", "בבעלים", "וזה", "אהרן", "ובניו", "סומכין", "בו", "אמר", "לו", "אף", "זה", "אהרן", "ובניו", "מתכפרין", "בו"]
def paragraph8 : List String := ["אמר", "ר'", "ירמיה", "ואזדו", "לטעמייהו"]
def paragraph9 : List String := ["דתניא", "(ויקרא", "טז,", "לג)", "וכפר", "את", "מקדש", "הקדש", "זה", "לפני", "ולפנים", "ואת", "אהל", "מועד", "זה", "היכל", "מזבח", "כמשמעו", "יכפר", "אלו", "העזרות", "כהנים", "כמשמען", "על", "כל", "עם", "הקהל", "אלו", "ישראל", "יכפר", "אלו", "הלוים"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev ownerTest169 (hands atoned : Bool) := !hands || atoned

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 2).take 2 = ["רבי", "שמעון"]) else
  if p = «aaron» then decide ((words.drop 10).take 1 = ["אהרן"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 23).take 2 = ["ר'", "ירמיה"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «aaron» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 4).take 5 = ["והלא", "אין", "סמיכה", "אלא", "בבעלים"] ∧
     (words.drop 16).take 6 = ["אף", "זה", "אהרן", "ובניו", "מתכפרין", "בו"]) ∧
    (ownerTest169 true a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «aaron» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 22).take 5 = ["אמר", "ר'", "ירמיה", "ואזדו", "לטעמייהו"] ∧
     (words.drop 48).take 11 = ["כהנים", "כמשמען", "על", "כל", "עם", "הקהל", "אלו", "ישראל", "יכפר", "אלו", "הלוים"]) ∧
    ((["priests","Israelites","Levites"] : List String)[2]? = some "Levites") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheScapegoatAndPriestlyOwnership
