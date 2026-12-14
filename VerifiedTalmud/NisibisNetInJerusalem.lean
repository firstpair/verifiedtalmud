import VerifiedTalmud.Catalog
/-! 3b:12. The flag records that he was found to be a gentile. The story sets Rabbi Yehuda ben Beteira in Nisibis while the Temple stood, which points to the earlier sage of that name. The flags record his being in Nisibis and his advice taking effect in Jerusalem. -/
namespace Talmud.NisibisNetInJerusalem
open Catalog

def words : List String := ["אמרו", "ליה", "מאן", "אמר", "לך", "הכי", "אמר", "להו", "רבי", "יהודה", "בן", "בתירא", "אמרו", "מאי", "האי", "דקמן", "בדקו", "בתריה", "ואשכחוהו", "דארמאה", "הוא", "וקטלוהו", "שלחו", "ליה", "לרבי", "יהודה", "בן", "בתירא", "שלם", "לך", "ר'", "יהודה", "בן", "בתירא", "דאת", "בנציבין", "ומצודתך", "פרוסה", "בירושלים"]

abbrev exposed (aramean : Bool) := aramean
abbrev reach (inNisibis effectInJerusalem : Bool) := inNisibis && effectInJerusalem

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-betera-(i)» then decide ((words.drop 9).take 3 = ["יהודה", "בן", "בתירא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yehudah-b-betera-(i)» = true ∧
     (words.drop 16).take 6 = ["בדקו", "בתריה", "ואשכחוהו", "דארמאה", "הוא", "וקטלוהו"]) ∧
    (exposed a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yehudah-b-betera-(i)» = true ∧
     (words.drop 34).take 5 = ["דאת", "בנציבין", "ומצודתך", "פרוסה", "בירושלים"]) ∧
    (reach a b = true ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.NisibisNetInJerusalem
