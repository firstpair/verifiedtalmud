import VerifiedTalmud.Catalog
/-! 44a:14. The flags mark pleading with God and Pinchas’s zealous act. Rabbi Elazar reads “vayfalel”: Pinchas argued with his Maker, and the plague stopped. Rav Naḥman’s phrase “he came and cast them down before God” is said of him as well. “Over these shall twenty-four thousand of Israel fall?” -/
namespace Talmud.PinchasPrayedAndTheDeadFell
open Catalog

def words : List String := ["מאי", "טעמא", "אילימא", "משום", "דכתיב", "ויציקום", "לפני", "ה'", "ואמר", "רב", "נחמן", "בא", "וחבטן", "לפני", "המקום", "אטו", "פנחס", "לא", "עביד", "הכי", "(דכתיב)", "(תהלים", "קו,", "ל)", "ויעמד", "פנחס", "ויפלל", "ותעצר", "המגפה", "ואמר", "ר'", "אלעזר", "ויתפלל", "לא", "נאמר", "אלא", "ויפלל", "מלמד", "שעשה", "פלילות", "עם", "קונו", "בא", "וחבטן", "לפני", "המקום", "אמר", "לפניו", "רבונו", "של", "עולם", "על", "אלו", "יפלו", "עשרים", "וארבעה", "אלף", "מישראל", "דכתיב", "(במדבר", "כה,", "ט)", "ויהיו", "המתים", "במגפה", "ארבעה", "ועשרים", "אלף"]

abbrev plagueStopped (pleaded zealous : Bool) : Bool := pleaded && zealous
abbrev dead (thousands : Nat) : Nat := thousands * 1000

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 9).take 2 = ["רב", "נחמן"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 30).take 2 = ["ר'", "אלעזר"]) else
  if p = «pinchas» then decide ((words.drop 16).take 1 = ["פנחס"]) else
  false

theorem textualCase (z : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «pinchas» = true ∧
     (words.drop 24).take 5 = ["ויעמד", "פנחס", "ויפלל", "ותעצר", "המגפה"]) ∧
    (plagueStopped true true = true ∧ plagueStopped false z = false) := by
  refine ⟨by decide, ?_⟩
  cases z <;> decide

theorem consequence  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «pinchas» = true ∧
     (words.drop 53).take 5 = ["יפלו", "עשרים", "וארבעה", "אלף", "מישראל"]) ∧
    (dead 24 = 24000) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PinchasPrayedAndTheDeadFell
