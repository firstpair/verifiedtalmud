import VerifiedTalmud.Catalog
/-! 91a:10–12. The numbers order the tannaim of the mishna: 1 Rabbi Yosei, 2 Rabbi Elazar (left unnamed: which Elazar is not settled), 3 Rabbi Shimon (bar Yoḥai); earlier concede to later. Rabbi Shimon: the flag says the matter falls after the husband’s death; relations of the yavam are not penalized, matters during his lifetime are. -/
namespace Talmud.WhoConcedesOverTheEarningsAndKetubah
open Catalog

def paragraph10 : List String := ["רבי", "יוחנן", "אמר", "קמאי", "מודו", "לבתראי", "בתראי", "לא", "מודו", "לקמאי", "ר'", "יוסי", "מודי", "ליה", "לר'", "אלעזר", "כתובה", "דמדידיה", "לדידה", "לא", "קניס", "וכ\"ש", "מציאתה", "ומעשה", "ידיה", "דמדידה", "לדידיה"]
def paragraph11 : List String := ["ור'", "אלעזר", "לא", "מודי", "ליה", "מציאתה", "ומעשה", "ידיה", "הוא", "דמדידה", "לדידיה", "לא", "קניס", "אבל", "כתובה", "דמדידיה", "לדידה", "קניס"]
def paragraph12 : List String := ["ותרוייהו", "מודו", "ליה", "לר'", "שמעון", "ומה", "הני", "דמחיים", "לא", "קנסי", "ביאה", "דלאחר", "מיתה", "לא", "כ\"ש", "ור'", "שמעון", "לא", "מודי", "להו", "ביאה", "הוא", "דלאחר", "מיתה", "לא", "קניס", "אבל", "הני", "דמחיים", "קניס:"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev concedes (p : Person) (i j : Nat) : Bool := if p = «rabbi-yochanan-b-napacha» then decide (i < j) else decide (j < i)
abbrev penalized (p : Person) (afterDeath : Bool) : Bool := if p = «shimon-bar-yochai» then !afterDeath else false

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 2 = ["רבי", "יוחנן"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 10).take 2 = ["ר'", "יוסי"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 48).take 2 = ["לר'", "שמעון"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 3).take 7 = ["קמאי", "מודו", "לבתראי", "בתראי", "לא", "מודו", "לקמאי"]) ∧
    (concedes «rabbi-yochanan-b-napacha» 1 2 = true ∧ concedes «rabbi-yochanan-b-napacha» 2 3 = true ∧ concedes «rabbi-yochanan-b-napacha» 2 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 65).take 9 = ["ביאה", "הוא", "דלאחר", "מיתה", "לא", "קניס", "אבל", "הני", "דמחיים"]) ∧
    (penalized «shimon-bar-yochai» a = !a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.WhoConcedesOverTheEarningsAndKetubah
