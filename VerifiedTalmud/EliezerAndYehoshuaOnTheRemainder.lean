import VerifiedTalmud.Catalog
/-! 78a:15. Using availability as the two inputs, Rabbi Eliezer and Rabbi Yehoshua differ on using the blood exactly when the blood remains and the meat is missing. Rabbi Yehoshua’s requirement of both parts makes the test symmetric. Applying Rabbi Eliezer’s rule in both directions as a comparison yields the same joint test. -/
namespace Talmud.EliezerAndYehoshuaOnTheRemainder
open Catalog

def words : List String := ["דברי", "רבי", "אליעזר", "בזבחים", "שהיה", "אומר", "דם", "אע\"פ", "שאין", "בשר", "דברי", "רבי", "יהושע", "בזבחים", "שהיה", "אומר", "אם", "אין", "דם", "אין", "בשר", "אם", "אין", "בשר", "אין", "דם", "דברי", "רבי", "אליעזר", "במנחות", "שהיה", "אומר", "קומץ", "אע\"פ", "שאין", "שם", "שירים", "ודברי", "רבי", "יהושע", "במנחות", "שהיה", "אומר", "אם", "אין", "שם", "שירים", "אין", "קומץ", "אם", "אין", "קומץ", "אין", "שירים"]

def lenient (part _rest : Bool) := part
def strict (part rest : Bool) := part && rest

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 1).take 2 = ["רבי", "אליעזר"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 11).take 2 = ["רבי", "יהושע"]) else
  false

theorem textualCase (blood meat : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 6).take 4 = ["דם", "אע\"פ", "שאין", "בשר"] ∧
     (words.drop 21).take 5 = ["אם", "אין", "בשר", "אין", "דם"]) ∧
    (lenient blood meat ≠ strict blood meat ↔ blood = true ∧ meat = false) := by
  refine ⟨by decide, ?_⟩
  cases blood <;> cases meat <;> decide

theorem consequence (handful rest : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 32).take 5 = ["קומץ", "אע\"פ", "שאין", "שם", "שירים"] ∧
     (words.drop 49).take 5 = ["אם", "אין", "קומץ", "אין", "שירים"]) ∧
    (strict handful rest = (lenient handful rest && lenient rest handful)) := by
  refine ⟨by decide, ?_⟩
  cases handful <;> cases rest <;> decide

end Talmud.EliezerAndYehoshuaOnTheRemainder
