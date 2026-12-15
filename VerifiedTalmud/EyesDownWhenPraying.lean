import VerifiedTalmud.Catalog
/-! 105b:4. One who prays must direct his eyes downward; the flags mark eyes down and heart upward. “My eyes and my heart shall be there”; the other Sage’s view and Rabbi Yose’s resolution follow past this range. Rabbi Yose is the Tanna ben Ḥalafta, Rabbi Ḥiyya the Tanna and Rabbi Shimon the son of Rabbi. -/
namespace Talmud.EyesDownWhenPraying
open Catalog

def words : List String := ["מאן", "חכמים", "רבי", "יוסי", "היא", "דר'", "חייא", "ור'", "שמעון", "בר", "רבי", "הוו", "יתבי", "פתח", "חד", "מינייהו", "ואמר", "המתפלל", "צריך", "שיתן", "עיניו", "למטה", "שנאמר", "(מלכים", "א", "ט,", "ג)", "והיו", "עיני", "ולבי", "שם", "כל", "הימים"]

abbrev proper (eyesDown heartUp : Bool) : Bool := eyesDown && heartUp

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 2).take 3 = ["רבי", "יוסי", "היא"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 5).take 2 = ["דר'", "חייא"]) else
  if p = «rabbi-shimon-b-rabbi» then decide ((words.drop 7).take 4 = ["ור'", "שמעון", "בר", "רבי"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «rabbi-shimon-b-rabbi» = true ∧
     (words.drop 17).take 5 = ["המתפלל", "צריך", "שיתן", "עיניו", "למטה"]) ∧
    (proper true true = true ∧ proper false h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «rabbi-shimon-b-rabbi» = true ∧
     (words.drop 27).take 6 = ["והיו", "עיני", "ולבי", "שם", "כל", "הימים"]) ∧
    (proper e false = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.EyesDownWhenPraying
