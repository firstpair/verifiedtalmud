import VerifiedTalmud.Catalog
/-! 132a:1–2. Both readings treat the deathbed grant as stewardship. Leave its extension to the healthy grantor undecided. Use an estate of twelve equal units per block so that all three shares divide exactly. No claim that the remainder pays the debt in full is made. -/
namespace Talmud.WhatRemainsAfterTheGift
open Catalog

def paragraph1 : List String := ["בעי", "רבא", "בבריא", "היאך", "בשכ\"מ", "הוא", "דניחא", "ליה", "דלישתמעון", "מלה", "אבל", "בבריא", "הא", "קאי", "איהו", "או", "דלמא", "בריא", "נמי", "ניחא", "ליה", "דלישתמעון", "מלה", "מהשתא"]
def paragraph2 : List String := ["תא", "שמע", "הכותב", "פירות", "נכסיו", "לאשתו", "גובה", "כתובתה", "מן", "הקרקע", "למחצה", "לשליש", "ולרביע", "גובה", "כתובתה", "מן", "השאר"]

def words : List String := paragraph1 ++ paragraph2
abbrev stewardship (extend healthy : Bool) := extend || !healthy
abbrev remainder (units divisor : Nat) := units - units / divisor

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["בעי", "רבא"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 4 = ["בעי", "רבא", "בבריא", "היאך"] ∧
     (words.drop 15).take 9 = ["או", "דלמא", "בריא", "נמי", "ניחא", "ליה", "דלישתמעון", "מלה", "מהשתא"]) ∧
    (stewardship true h ≠ stewardship false h ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (n : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 34).take 7 = ["למחצה", "לשליש", "ולרביע", "גובה", "כתובתה", "מן", "השאר"]) ∧
    (remainder (12*n) 2 = 6*n ∧ remainder (12*n) 3 = 8*n ∧ remainder (12*n) 4 = 9*n) := by
  refine ⟨by decide, ?_⟩
  unfold remainder; omega

end Talmud.WhatRemainsAfterTheGift
