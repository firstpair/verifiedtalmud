import VerifiedTalmud.Catalog
/-! 32b:10. Model the stated occasion for repetition without promising an answer. The imperative to strengthen the heart intervenes between the opening and renewed appeal. -/
namespace Talmud.ReturningToPrayerAfterNoAnswer
open Catalog

def words : List String := ["א\"ר", "חמא", "בר'", "חנינא", "אם", "ראה", "אדם", "שהתפלל", "ולא", "נענה", "יחזור", "ויתפלל", "שנאמר", "(תהלים", "כז,", "יד)", "קוה", "אל", "ה'", "חזק", "ויאמץ", "לבך", "וקוה", "אל", "ה':"]

abbrev retry (prayed answered : Bool) := prayed && !answered
abbrev verse := words.drop 16

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hama-b-r-hanina» then decide ((words.drop 0).take 4 = ["א\"ר", "חמא", "בר'", "חנינא"]) else
  false

theorem textualCase (p a : Bool) :
    (inPassage «rabbi-hama-b-r-hanina» = true ∧
     (words.drop 4).take 8 = ["אם", "ראה", "אדם", "שהתפלל", "ולא", "נענה", "יחזור", "ויתפלל"]) ∧
    (retry p a = true ↔ p = true ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases a <;> decide

theorem consequence  :
    (inPassage «rabbi-hama-b-r-hanina» = true ∧
     (words.drop 16).take 9 = ["קוה", "אל", "ה'", "חזק", "ויאמץ", "לבך", "וקוה", "אל", "ה':"]) ∧
    (verse.take 1 = ["קוה"] ∧ (verse.drop 3).take 3 = ["חזק","ויאמץ","לבך"] ∧ (verse.drop 6).take 1 = ["וקוה"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ReturningToPrayerAfterNoAnswer
