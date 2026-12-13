import VerifiedTalmud.Catalog
/-! 112a:8. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.SmallSabbathChange
open Catalog

def words : List String := ["תנא", "דבי", "אליהו", "אע\"פ", "שאמר", "ר\"ע", "עשה", "שבתך", "חול", "ואל", "תצטרך", "לבריות", "אבל", "עושה", "הוא", "דבר", "מועט", "בתוך", "ביתו", "מאי", "נינהו", "אמר", "רב", "פפא", "כסא", "דהרסנא", "כדתנן", "ר'", "יהודה", "בן", "תימא", "אומר", "הוי", "עז", "כנמר", "וקל", "כנשר", "רץ", "כצבי", "וגבור", "כארי", "לעשות", "רצון", "אביך", "שבשמים"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rabbi-akiva» then atWords ["ר\"ע"] else
  if p = «rav-pappa» then atWords ["רב", "פפא"] else
  if p = «yehudah-b-tema» then atWords ["יהודה", "בן", "תימא"] else
  []

theorem exampleDish :
    witness «rabbi-akiva» = [5] ∧
    witness «rav-pappa» = [22] ∧
    atWords ["עשה", "שבתך", "חול"] = [6] ∧
    atWords ["דבר", "מועט"] = [15] ∧
    atWords ["כסא", "דהרסנא"] = [24] := by decide

theorem animals :
    witness «rav-pappa» = [22] ∧
    witness «yehudah-b-tema» = [28] ∧
    atWords ["עז", "כנמר"] = [33] ∧
    atWords ["וקל", "כנשר"] = [35] ∧
    atWords ["רץ", "כצבי"] = [37] ∧
    atWords ["וגבור", "כארי"] = [39] := by decide

end Talmud.SmallSabbathChange
