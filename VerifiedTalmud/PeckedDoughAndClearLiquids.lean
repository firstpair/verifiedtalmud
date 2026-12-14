import VerifiedTalmud.Catalog
/-! 80b:2–3. Only with white liquid; with red liquid any peck would show. The first flag is peck holes; the second that a mark would show. Rabbi Yoḥanan says Rabbi Yehoshua ben Levi heard the ruling without its reason: it refers to clear liquid, in which a child’s reflection is seen, not murky liquid. -/
namespace Talmud.PeckedDoughAndClearLiquids
open Catalog

def paragraph2 : List String := ["א\"ר", "יהושע", "בן", "לוי", "לא", "שנו", "אלא", "במשקים", "לבנים", "אבל", "במשקים", "אדומים", "אם", "איתא", "דנקיר", "מידע", "ידיע", "ודילמא", "בלעתינהו", "עיסה"]
def paragraph3 : List String := ["א\"ר", "יוחנן", "דבר", "זה", "שמע", "בריבי", "ופירושו", "לא", "שמע", "לא", "שנו", "אלא", "במשקים", "צלולים", "שבבואה", "של", "תינוק", "ניכר", "בה", "אבל", "משקים", "עכורים", "לא"]

def words : List String := paragraph2 ++ paragraph3
abbrev suspended (holes markWouldShow : Bool) := holes && !markWouldShow

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 0).take 4 = ["א\"ר", "יהושע", "בן", "לוי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 20).take 4 = ["א\"ר", "יוחנן", "דבר", "זה"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 4).take 5 = ["לא", "שנו", "אלא", "במשקים", "לבנים"]) ∧
    (suspended true false = true ∧ suspended h true = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 29).take 5 = ["לא", "שנו", "אלא", "במשקים", "צלולים"]) ∧
    (suspended false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.PeckedDoughAndClearLiquids
