import VerifiedTalmud.Catalog
/-! 34b:17. Count the far and the near once each. The flag records fluent speech of the lips. The Mishnah’s story treats fluency in prayer as a sign of acceptance. -/
namespace Talmud.PeaceFarAndNear
open Catalog

def words : List String := ["אמרו", "עליו", "על", "רבי", "חנינא", "וכו':", "מנא", "הני", "מילי", "א\"ר", "יהושע", "בן", "לוי", "דאמר", "קרא", "(ישעיהו", "נז,", "יט)", "בורא", "ניב", "שפתים", "שלום", "שלום", "לרחוק", "ולקרוב", "אמר", "ה'", "ורפאתיו"]

abbrev accepted (fluent : Bool) := fluent

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 10).take 3 = ["יהושע", "בן", "לוי"]) else
  false

theorem textualCase (f n : Nat) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 21).take 4 = ["שלום", "שלום", "לרחוק", "ולקרוב"]) ∧
    (f = 1 → n = 1 → f + n = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 18).take 3 = ["בורא", "ניב", "שפתים"]) ∧
    (accepted a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.PeaceFarAndNear
