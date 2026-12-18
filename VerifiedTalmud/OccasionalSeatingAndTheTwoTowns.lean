import VerifiedTalmud.Catalog
/-! 20b:1. Rabbi Hiyya and his sons report the dispute at 20a:11. Rabbi Dosa counts occasional sitting while the Sages require regular use. The agreed poles are Usha and Tiberias. Varying occasional use cannot undo regular use. -/
namespace Talmud.OccasionalSeatingAndTheTwoTowns
open Catalog

def words : List String := ["שהן", "טמאות", "ושל", "טבריא", "שהן", "טהורות", "על", "מה", "נחלקו", "על", "שאר", "מקומות", "מר", "סבר", "כיון", "דליכא", "דיתיב", "עלייהו", "כדטבריא", "דמיין", "ומר", "סבר", "כיון", "דמקרי", "ויתבי", "עלייהו", "כדאושא", "דמיין"]

def context20ap11 : List String := ["ואזדא", "ריש", "לקיש", "לטעמיה", "דאמר", "ריש", "לקיש", "הריני", "כפרת", "רבי", "חייא", "ובניו", "שבתחלה", "כשנשתכחה", "תורה", "מישראל", "עלה", "עזרא", "מבבל", "ויסדה", "חזרה", "ונשתכחה", "עלה", "הלל", "הבבלי", "ויסדה", "חזרה", "ונשתכחה", "עלו", "רבי", "חייא", "ובניו", "ויסדוה", "וכן", "אמר", "רבי", "חייא", "ובניו", "לא", "נחלקו", "רבי", "דוסא", "וחכמים", "על", "מחצלות", "של", "אושא"]
abbrev seating2092 (regular occasional : Bool) := regular || occasional
def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((context20ap11.drop 35).take 2 = ["רבי", "חייא"]) else
  if p = «rabbi-dosa» then decide ((context20ap11.drop 40).take 2 = ["רבי", "דוסא"]) else
  false

theorem textualCase (r o : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     inPassage «rabbi-dosa» = true ∧
     (words.drop 12).take 8 = ["מר", "סבר", "כיון", "דליכא", "דיתיב", "עלייהו", "כדטבריא", "דמיין"] ∧
     (words.drop 22).take 6 = ["כיון", "דמקרי", "ויתבי", "עלייהו", "כדאושא", "דמיין"]) ∧
    (seating2092 r o ≠ r ↔ r = false ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases o <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     inPassage «rabbi-dosa» = true ∧
     (words.drop 0).take 6 = ["שהן", "טמאות", "ושל", "טבריא", "שהן", "טהורות"]) ∧
    ((∀ o, seating2092 r o = r) ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.OccasionalSeatingAndTheTwoTowns
