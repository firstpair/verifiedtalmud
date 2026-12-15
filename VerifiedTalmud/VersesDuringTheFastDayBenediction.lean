import VerifiedTalmud.Catalog
/-! 39b:13. The three verses Jeremiah 14:7–9, as the English lists them; the Hebrew quotes the first two and continues with וגו׳. Rav Aḥa bar Ya’akov; anyone the model marks as giving them is he. -/
namespace Talmud.VersesDuringTheFastDayBenediction
open Catalog

def words : List String := ["במנחתא", "דתעניתא", "מאי", "אמרי", "אמר", "רב", "אחא", "בר", "יעקב", "(ירמיהו", "יד,", "ז)", "אם", "עונינו", "ענו", "בנו", "ה'", "עשה", "למען", "שמך", "(ירמיהו", "יד,", "ח)", "מקוה", "ישראל", "מושיעו", "בעת", "צרה", "למה", "תהיה", "כגר", "בארץ", "וגו'", "למה", "תהיה", "כאיש", "נדהם", "כגבור", "לא", "יוכל", "להושיע", "וגו'"]

abbrev versesSaid (fastAfternoon : Bool) : Nat := if fastAfternoon then 3 else 0
abbrev says (p : Person) : Bool := decide (p = «rav-aha-b-yaakov»)

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-yaakov» then decide ((words.drop 4).take 5 = ["אמר", "רב", "אחא", "בר", "יעקב"]) else
  false

theorem textualCase  :
    (inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 12).take 4 = ["אם", "עונינו", "ענו", "בנו"]) ∧
    (versesSaid true = 3 ∧ versesSaid false = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 4).take 5 = ["אמר", "רב", "אחא", "בר", "יעקב"]) ∧
    (∀ p : Person, says p = true → p = «rav-aha-b-yaakov») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

end Talmud.VersesDuringTheFastDayBenediction
