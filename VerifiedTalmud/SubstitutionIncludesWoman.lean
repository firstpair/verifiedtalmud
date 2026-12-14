import VerifiedTalmud.Catalog
/-! 2b:2. The first flag marks a man, the second the inclusion drawn from the doubled verb. For a person who is not a man, coverage depends entirely on the inclusion. -/
namespace Talmud.SubstitutionIncludesWoman
open Catalog

def words : List String := ["ר'", "יהודה", "האי", "ואם", "המר", "ימיר", "מאי", "עביד", "ליה", "לרבות", "את", "האשה", "וכדתניא", "לפי", "שכל", "הענין", "כולו", "אינו", "מדבר", "אלא", "לשון", "זכר", "שנאמר", "לא", "יחליפנו", "ולא", "ימיר", "אותו", "אשה", "מנין", "ת\"ל", "ואם", "המר", "ימיר", "לרבות", "את", "האשה"]

abbrev covered (male extension : Bool) := male || extension

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 1).take 1 = ["יהודה"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 17).take 5 = ["אינו", "מדבר", "אלא", "לשון", "זכר"]) ∧
    (covered m false = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 9).take 3 = ["לרבות", "את", "האשה"]) ∧
    (covered false e = true ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.SubstitutionIncludesWoman
