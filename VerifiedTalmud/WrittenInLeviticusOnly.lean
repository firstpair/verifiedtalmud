import VerifiedTalmud.Catalog
/-! 5b:1. His derivation from “so” at 5a:13 covers what is written in the Exodus portion. A detail written only in Leviticus needs another source. Rav Nahman bar Yitzhak, Rav Mesharshiya and Rav Ashi each give one at 5b:2. -/
namespace Talmud.WrittenInLeviticusOnly
open Catalog

def words : List String := ["מילתא", "דכתיבא", "בהאי", "ענינא", "מילתא", "דלא", "כתיבא", "בהאי", "ענינא", "מנא", "לן"]

def context5ap13 : List String := ["מאי", "טעמא", "דמ\"ד", "כל", "הכתוב", "בהן", "מעכב", "אמר", "רבי", "יצחק", "בר", "ביסנא", "אמר", "קרא", "(שמות", "כט,", "לה)", "ועשית", "לאהרן", "ולבניו", "ככה", "ככה", "עיכובא", "הוא", "תינח", "כל"]
def context5bp2 : List String := ["אמר", "רב", "נחמן", "בר", "יצחק", "יליף", "פתח", "פתח", "רב", "משרשיא", "אמר", "(ויקרא", "ח,", "לה)", "ושמרתם", "את", "משמרת", "ה'", "עכובא", "רב", "אשי", "אמר", "(ויקרא", "ח,", "לה)", "כי", "כן", "צויתי", "עכובא"]
abbrev covered2181 (exodus _leviticus : Bool) := exodus
abbrev answered2181 (exodus leviticus : Bool) := exodus || leviticus
def inPassage (p : Person) : Bool :=
  if p = «rav-yitzhak-b-bisna» then decide ((context5ap13.drop 8).take 4 = ["רבי", "יצחק", "בר", "ביסנא"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((context5bp2.drop 1).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  if p = «rav-mesharshiya» then decide ((context5bp2.drop 8).take 2 = ["רב", "משרשיא"]) else
  if p = «rav-ashi» then decide ((context5bp2.drop 19).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rav-yitzhak-b-bisna» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rav-mesharshiya» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 0).take 4 = ["מילתא", "דכתיבא", "בהאי", "ענינא"]) ∧
    (covered2181 true l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (e l : Bool) :
    (inPassage «rav-yitzhak-b-bisna» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rav-mesharshiya» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 4).take 7 = ["מילתא", "דלא", "כתיבא", "בהאי", "ענינא", "מנא", "לן"]) ∧
    (covered2181 false true = false ∧ answered2181 e l = (e || l)) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases l <;> decide

end Talmud.WrittenInLeviticusOnly
