import VerifiedTalmud.Catalog
/-! 17b:9–11. A true flag denotes the joining of boundaries and a false flag the joining of courtyards. The flag marks a prohibition written with the word al. Rav Aḥa bar Yaakov challenges this premise in the same paragraph, so the theorem records the premise only. -/
namespace Talmud.BoundaryEruvLashes
open Catalog

def paragraph9 : List String := ["ומלערב:", "אמרי", "דבי", "רבי", "ינאי", "לא", "שנו", "אלא", "עירובי", "חצירות", "אבל", "עירובי", "תחומין", "חייבין"]
def paragraph10 : List String := ["דתני", "רבי", "חייא", "לוקין", "על", "עירובי", "תחומין", "דבר", "תורה"]
def paragraph11 : List String := ["מתקיף", "לה", "רבי", "יונתן", "וכי", "לוקין", "על", "לאו", "שבאל", "מתקיף", "רב", "אחא", "בר", "יעקב", "אלא", "מעתה", "דכתיב", "(ויקרא", "יט,", "לא)", "אל", "תפנו", "אל", "האובות", "ואל", "הידעונים", "ה\"נ", "דלא", "לקי"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev campExempt (boundary : Bool) := !boundary
abbrev lashes (writtenAl : Bool) := !writtenAl

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yannai» then decide ((words.drop 4).take 1 = ["ינאי"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 16).take 1 = ["חייא"]) else
  if p = «rabbi-yonatan» then decide ((words.drop 26).take 1 = ["יונתן"]) else
  if p = «rav-aha-b-yaakov» then decide ((words.drop 34).take 3 = ["אחא", "בר", "יעקב"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-yannai» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 5).take 9 = ["לא", "שנו", "אלא", "עירובי", "חצירות", "אבל", "עירובי", "תחומין", "חייבין"]) ∧
    (campExempt b = true ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-yannai» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 27).take 5 = ["וכי", "לוקין", "על", "לאו", "שבאל"]) ∧
    (lashes a = false ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.BoundaryEruvLashes
