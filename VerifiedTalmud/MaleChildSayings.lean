import VerifiedTalmud.Catalog
/-! 31b:5–6. The flag marks a male child. The saying is reported by Rabbi Yitzḥak in Rabbi Ami’s name. Both sayings read the word for male as containing the word כר. Count one for each. -/
namespace Talmud.MaleChildSayings
open Catalog

def paragraph5 : List String := ["ואמר", "רבי", "יצחק", "אמר", "רבי", "אמי", "כיון", "שבא", "זכר", "בעולם", "בא", "שלום", "בעולם", "שנאמר", "(ישעיהו", "טז,", "א)", "שלחו", "כר", "מושל", "ארץ", "זכר", "זה", "כר"]
def paragraph6 : List String := ["ואמר", "ר'", "יצחק", "דבי", "רבי", "אמי", "בא", "זכר", "בעולם", "בא", "ככרו", "בידו", "זכר", "זה", "כר", "דכתיב", "(מלכים", "ב", "ו,", "כג)", "ויכרה", "להם", "כירה", "גדולה"]

def words : List String := paragraph5 ++ paragraph6
abbrev accompanied (male : Bool) := male

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 0).take 3 = ["ואמר", "רבי", "יצחק"]) else
  if p = «rabbi-ammi» then decide ((words.drop 5).take 1 = ["אמי"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 6).take 7 = ["כיון", "שבא", "זכר", "בעולם", "בא", "שלום", "בעולם"]) ∧
    (accompanied m = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (a b : Nat) :
    (inPassage «rabbi-yitzhak» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 30).take 6 = ["בא", "זכר", "בעולם", "בא", "ככרו", "בידו"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.MaleChildSayings
