import VerifiedTalmud.Catalog
/-! 16a:13–14. Forty-three presentations on Yom Kippur, eleven of the bull of the anointed priest and eleven of the bull for a communal error make sixty-five. The first flag marks the view of Rabbi Meir (ר"מ), the second that the improper intent covered every permitting factor. Rabbi Meir imposes karet for piggul in any set; the Rabbis only when all the permitting factors were rendered piggul, and the Gemara notes that they disagree here too. -/
namespace Talmud.InnerAltarPresentationsAndPiggul
open Catalog

def paragraph13 : List String := ["אבל", "דמים", "הניתנין", "על", "מזבח", "הפנימי", "כגון", "מ\"ג", "של", "יום", "הכיפורים", "ואחת", "עשרה", "של", "פר", "כהן", "משוח", "ואחת", "עשרה", "של", "פר", "העלם", "דבר", "של", "ציבור", "פיגל", "בין", "בראשונה", "בין", "בשניה", "ובין", "בשלישית", "ר\"מ", "אומר", "פיגול", "וחייבין", "עליו", "כרת", "וחכ\"א", "אין", "בו", "כרת", "עד", "שיפגל", "בכל", "המתיר"]
def paragraph14 : List String := ["קתני", "מיהא", "פיגל", "בין", "בראשונה", "בין", "בשניה", "ובין", "בשלישית", "ופליגי"]

def words : List String := paragraph13 ++ paragraph14
abbrev innerPresentations (yomKippur anointedBull communalBull : Nat) : Nat := yomKippur + anointedBull + communalBull
abbrev karetFor (meirView allPermitters : Bool) : Bool := meirView || allPermitters

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 32).take 1 = ["ר\"מ"]) else
  false

theorem textualCase (y a c : Nat) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 11).take 6 = ["ואחת", "עשרה", "של", "פר", "כהן", "משוח"]) ∧
    (y = 43 → a = 11 → c = 11 → innerPresentations y a c = 65) := by
  refine ⟨by decide, ?_⟩
  unfold innerPresentations
  omega

theorem consequence (m a : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 46).take 10 = ["קתני", "מיהא", "פיגל", "בין", "בראשונה", "בין", "בשניה", "ובין", "בשלישית", "ופליגי"]) ∧
    (karetFor m a = true ↔ m = true ∨ a = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases a <;> decide

end Talmud.InnerAltarPresentationsAndPiggul
