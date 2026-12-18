import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 92a:17–18. A true flag marks the term כירה. The reading in the name of Rabbi Shimon ben Yehotzadak treats it as a term of sale. The paragraph reads the fifteen of the verse as the fifteenth of Nisan. A thirty-day month is assumed. -/
namespace Talmud.FifteenthOfNisanReading
open Catalog

def paragraph17 : List String := ["(הושע", "ג,", "ב)", "ואכרה", "לי", "בחמשה", "עשר", "כסף", "א\"ר", "יוחנן", "משום", "ר'", "שמעון", "בן", "יהוצדק", "אין", "כירה", "אלא", "לשון", "מכירה", "שנאמר", "(בראשית", "נ,", "ה)", "בקברי", "אשר", "כריתי", "לי"]
def paragraph18 : List String := ["בחמשה", "עשר", "זה", "ט\"ו", "בניסן", "שבו", "נגאלו", "ישראל", "ממצרים", "כסף", "אלו", "צדיקים", "וכן", "הוא", "אומר", "(משלי", "ז,", "כ)", "צרור", "הכסף", "לקח", "בידו"]

def words : List String := paragraph17 ++ paragraph18
abbrev sale (kirah : Bool) := kirah

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 9).take 1 = ["יוחנן"]) else
  if p = «rabbi-shimon-b-yehotsadak» then decide ((words.drop 12).take 3 = ["שמעון", "בן", "יהוצדק"]) else
  false


def participant (p : Person) : Bool :=
  if p = «hoshea-(the-prophet)» then decide ((paragraph17.drop 0).take 1 = ["(הושע"]) else
  false

theorem textualCase (k : Bool) :
    (participant «hoshea-(the-prophet)» = true) ∧
    ((inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-yehotsadak» = true ∧
     (words.drop 15).take 5 = ["אין", "כירה", "אלא", "לשון", "מכירה"]) ∧
    (sale k = true ↔ k = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (d : Nat) :
    (participant «hoshea-(the-prophet)» = true) ∧
    ((inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-yehotsadak» = true ∧
     (words.drop 33).take 4 = ["שבו", "נגאלו", "ישראל", "ממצרים"]) ∧
    (d = 15 → 30 - d = 15)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

end Talmud.FifteenthOfNisanReading
