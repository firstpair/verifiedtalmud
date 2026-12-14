import VerifiedTalmud.Catalog
/-! 56b:15–16. The teaching gives ten in all, seven of them already accepted by the descendants of Noah. The list names courts, the Sabbath and honoring parents. Rav Yehuda reads “as He commanded you” as pointing to Marah. -/
namespace Talmud.CommandsAtMarah
open Catalog

def paragraph15 : List String := ["דינין", "בני", "נח", "איפקוד", "והתניא", "עשר", "מצות", "נצטוו", "ישראל", "במרה", "שבע", "שקיבלו", "עליהן", "בני", "נח", "והוסיפו", "עליהן", "דינין", "ושבת", "וכיבוד", "אב", "ואם"]
def paragraph16 : List String := ["דינין", "דכתיב", "(שמות", "טו,", "כה)", "שם", "שם", "לו", "חוק", "ומשפט", "שבת", "וכיבוד", "אב", "ואם", "דכתיב", "(דברים", "ה,", "יא)", "כאשר", "צוך", "ה'", "אלהיך", "ואמר", "רב", "יהודה", "כאשר", "צוך", "במרה"]

def words : List String := paragraph15 ++ paragraph16
abbrev addedAtMarah : List String := ["דינין", "שבת", "כיבוד אב ואם"]

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 45).take 2 = ["רב", "יהודה"]) else
  false

theorem textualCase (t n : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 5).take 10 = ["עשר", "מצות", "נצטוו", "ישראל", "במרה", "שבע", "שקיבלו", "עליהן", "בני", "נח"]) ∧
    (t = 10 → n = 7 → t - n = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 47).take 3 = ["כאשר", "צוך", "במרה"]) ∧
    (addedAtMarah.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CommandsAtMarah
