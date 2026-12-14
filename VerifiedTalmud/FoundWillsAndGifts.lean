import VerifiedTalmud.Catalog
/-! 19a:17–19. A true flag means he said “give”. The inference is that the deed is then handed over. The teaching withholds them whether or not both agree, which contradicts the inference. Rabbi Abba bar Memel then says there is no difficulty. -/
namespace Talmud.FoundWillsAndGifts
open Catalog

def paragraph17 : List String := ["טעמא", "דלא", "אמר", "תנו", "הא", "אמר", "תנו", "נותנין"]
def paragraph18 : List String := ["ורמינהו", "מצא", "דייתקאות", "אפותיקאות", "ומתנות", "אע\"פ", "ששניהם", "מודין", "לא", "יחזיר", "לא", "לזה", "ולא", "לזה"]
def paragraph19 : List String := ["אמר", "רבי", "אבא", "בר", "ממל", "לא", "קשיא"]

def words : List String := paragraph17 ++ paragraph18 ++ paragraph19
abbrev inferred (saidGive : Bool) := saidGive
abbrev taught (bothAdmit : Bool) := false

def inPassage (p : Person) : Bool :=
  if p = «rebbi-abba-b-rebbi-mamal» then decide ((words.drop 24).take 3 = ["אבא", "בר", "ממל"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rebbi-abba-b-rebbi-mamal» = true ∧
     (words.drop 0).take 8 = ["טעמא", "דלא", "אמר", "תנו", "הא", "אמר", "תנו", "נותנין"]) ∧
    (inferred g = true ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (a : Bool) :
    (inPassage «rebbi-abba-b-rebbi-mamal» = true ∧
     (words.drop 16).take 6 = ["לא", "יחזיר", "לא", "לזה", "ולא", "לזה"]) ∧
    (taught a = false ∧ inferred true ≠ taught a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.FoundWillsAndGifts
