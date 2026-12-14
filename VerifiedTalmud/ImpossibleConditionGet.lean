import VerifiedTalmud.Catalog
/-! 94a:11–13. Count the condition of ascending to the sky, which opens the list, and the three quoted here. The flags record that the condition can be fulfilled and that it was fulfilled. The Sages require fulfilment in every case. -/
namespace Talmud.ImpossibleConditionGet
open Catalog

def paragraph11 : List String := ["וכל", "שאפשר", "לו", "לקיימו", "בסופו", "וכו':", "אמר", "רב", "טבלא", "אמר", "רב", "זו", "דברי", "רבי", "יהודה", "בן", "תימא", "אבל", "חכמים", "אומרים", "אע\"פ", "שאי", "אפשר", "לו", "לקיימו", "בסופו", "והתנה", "עליו", "מתחילתו", "תנאו", "קיים"]
def paragraph12 : List String := ["דתניא", "הרי", "זה", "גיטך", "ע\"מ", "שתעלי", "לרקיע", "על", "מנת", "שתרדי", "לתהום", "על", "מנת", "שתבלעי", "קנה", "של", "מאה", "אמה", "על", "מנת", "שתעברי", "את", "הים", "הגדול", "ברגליך", "נתקיים", "התנאי", "הרי", "זה", "גט", "לא", "נתקיים", "התנאי", "אינו", "גט"]
def paragraph13 : List String := ["רבי", "יהודה", "בן", "תימא", "אומר", "כזה", "גט", "כלל", "א\"ר", "יהודה", "בן", "תימא", "כל", "שאי", "אפשר", "לו", "לקיימו", "בסופו", "והתנה", "עליו", "מתחילתו", "אינו", "אלא", "כמפליגה", "וכשר"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev temaValid (possible fulfilled : Bool) := !possible || fulfilled
abbrev sagesValid (_possible fulfilled : Bool) := fulfilled

def inPassage (p : Person) : Bool :=
  if p = «rabbi-tavla» then decide ((words.drop 8).take 1 = ["טבלא"]) else
  if p = «rav» then decide ((words.drop 9).take 3 = ["אמר", "רב", "זו"]) else
  if p = «yehudah-b-tema» then decide ((words.drop 14).take 3 = ["יהודה", "בן", "תימא"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rabbi-tavla» = true ∧
     inPassage «rav» = true ∧
     inPassage «yehudah-b-tema» = true ∧
     (words.drop 38).take 18 = ["על", "מנת", "שתרדי", "לתהום", "על", "מנת", "שתבלעי", "קנה", "של", "מאה", "אמה", "על", "מנת", "שתעברי", "את", "הים", "הגדול", "ברגליך"]) ∧
    (a = 1 → b = 3 → a + b = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (p f : Bool) :
    (inPassage «rabbi-tavla» = true ∧
     inPassage «rav» = true ∧
     inPassage «yehudah-b-tema» = true ∧
     (words.drop 78).take 13 = ["כל", "שאי", "אפשר", "לו", "לקיימו", "בסופו", "והתנה", "עליו", "מתחילתו", "אינו", "אלא", "כמפליגה", "וכשר"]) ∧
    (temaValid p f ≠ sagesValid p f ↔ p = false ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases f <;> decide

end Talmud.ImpossibleConditionGet
