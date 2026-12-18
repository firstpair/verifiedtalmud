import VerifiedTalmud.Catalog
/-! 54b:16–19. This is the proposed criterion in the objection. Birds are offered as the excluded case. Compare the proposed amplification in the cattle verse with the general-and-particular treatment of tithes raised in response. This models the challenge at this point. -/
namespace Talmud.WhatTheWordKolDoesNotSettle
open Catalog

def paragraph16 : List String := ["ואימא", "מה", "הפרט", "מפורש", "דבר", "שנבלתו", "מטמא", "במגע", "ובמשא", "אף", "כל", "דבר", "שנבלתו", "מטמא", "במגע", "ובמשא", "אבל", "עופות", "לא"]
def paragraph17 : List String := ["אמרי", "א\"כ", "נכתוב", "רחמנא", "חד", "פרטא", "הי", "נכתוב", "רחמנא", "אי", "כתב", "רחמנא", "שור", "ה\"א", "קרב", "לגבי", "מזבח", "אין", "שאינו", "קרב", "לגבי", "מזבח", "לא", "כתב", "רחמנא", "חמור", "ואי", "כתב", "רחמנא", "חמור", "ה\"א", "קדוש", "בבכורה", "אין", "שאין", "קדוש", "בבכורה", "לא", "כתב", "רחמנא", "שור"]
def paragraph18 : List String := ["אלא", "וכל", "בהמתך", "ריבויא", "הוא"]
def paragraph19 : List String := ["וכל", "היכא", "דכתב", "רחמנא", "כל", "ריבויא", "הוא", "והא", "גבי", "מעשר", "דכתיב", "כל", "וקא", "דרשינן", "ליה", "בכלל", "ופרט"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18 ++ paragraph19
inductive Context1242 where
  | cattle | tithe
  deriving DecidableEq
open Context1242
abbrev amplification1242 (c : Context1242) := c = cattle
abbrev proposed1242 (contact carrying : Bool) := contact && carrying

theorem textualCase (c b : Bool) :
    ((words.drop 4).take 5 = ["דבר", "שנבלתו", "מטמא", "במגע", "ובמשא"] ∧
     (words.drop 16).take 3 = ["אבל", "עופות", "לא"]) ∧
    (proposed1242 c b = false ↔ c = false ∨ b = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases b <;> decide

theorem consequence  :
    ((words.drop 60).take 5 = ["אלא", "וכל", "בהמתך", "ריבויא", "הוא"] ∧
     (words.drop 72).take 10 = ["והא", "גבי", "מעשר", "דכתיב", "כל", "וקא", "דרשינן", "ליה", "בכלל", "ופרט"]) ∧
    (amplification1242 cattle ∧ ¬ (∀ c, amplification1242 c)) := by
  refine ⟨by decide, ?_⟩
  exact ⟨rfl, fun h => (by decide : ¬ amplification1242 tithe) (h tithe)⟩

end Talmud.WhatTheWordKolDoesNotSettle
