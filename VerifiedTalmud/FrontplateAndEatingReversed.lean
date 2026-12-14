import VerifiedTalmud.Catalog
/-! 25b:4–5. The flags mark Rabbi Eliezer’s view and that the opinions are reversed. In the baraita as taught Rabbi Eliezer says it does and Rabbi Yosei that it does not. Rabbi Yosei here is the Tanna, Rabbi Yose ben Ḥalafta. The flags are as before. It reverses the opinions, so Rabbi Eliezer denies and Rabbi Yosei affirms. -/
namespace Talmud.FrontplateAndEatingReversed
open Catalog

def paragraph4 : List String := ["אימר", "דשמעת", "ליה", "לר'", "יוסי", "דלא", "קניס", "דמרצה", "ציץ", "על", "אכילות", "מי", "שמעת", "ליה", "והתניא", "ר'", "אליעזר", "אומר", "הציץ", "מרצה", "על", "אכילות", "רבי", "יוסי", "אומר", "אין", "הציץ", "מרצה", "על", "אכילות"]
def paragraph5 : List String := ["איפוך", "רבי", "אליעזר", "אומר", "אין", "הציץ", "מרצה", "על", "אכילות", "רבי", "יוסי", "אומר", "הציץ", "מרצה", "על", "אכילות"]

def words : List String := paragraph4 ++ paragraph5
abbrev effects (eliezerView reversed : Bool) : Bool := eliezerView != reversed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 3).take 3 = ["לר'", "יוסי", "דלא"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 14).take 4 = ["והתניא", "ר'", "אליעזר", "אומר"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 15).take 7 = ["ר'", "אליעזר", "אומר", "הציץ", "מרצה", "על", "אכילות"]) ∧
    (effects e false = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 30).take 6 = ["איפוך", "רבי", "אליעזר", "אומר", "אין", "הציץ"]) ∧
    (effects e true = !e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.FrontplateAndEatingReversed
