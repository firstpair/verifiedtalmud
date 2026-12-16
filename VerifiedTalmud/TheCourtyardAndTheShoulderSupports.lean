import VerifiedTalmud.Catalog
/-! 64a:15–16. The priests washed the courtyard without the Sages’ approval. The Sages also disputed Rabbi Yehuda’s account of the cup of mixed blood. For someone without an available hook, the continuation on 64b describes using hands on shoulders when the fourteenth falls on Shabbat. -/
namespace Talmud.TheCourtyardAndTheShoulderSupports
open Catalog

def paragraph15 : List String := ["כמעשהו", "בחול", "כך", "מעשהו", "בשבת", "אלא", "שהכהנים", "מדיחים", "את", "העזרה", "שלא", "ברצון", "חכמים", "ר'", "יהודה", "אומר", "כוס", "היה", "ממלא", "מדם", "התערובת", "זרקו", "זריקה", "אחת", "על", "גבי", "המזבח", "ולא", "הודו", "לו", "חכמים"]
def paragraph16 : List String := ["כיצד", "תולין", "ומפשיטין", "אונקליות", "של", "ברזל", "היו", "קבועים", "בכתלים", "ובעמודים", "שבהן", "תולין", "ומפשיטין", "כל", "מי", "שאין", "לו", "מקום", "לתלות", "ולהפשיט", "מקלות", "דקים", "וחלקים", "היו", "שם", "מניח", "על", "כתפו", "ועל", "כתף", "חבירו", "ותולה", "ומפשיט", "ר\"א", "אומר", "י\"ד"]

def words : List String := paragraph15 ++ paragraph16
abbrev approval317 (washing : Bool) := if washing then "without approval" else "disputed"
abbrev support317 (hooks shabbat : Bool) := if hooks then "hooks" else if shabbat then "hands" else "rods"

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 13).take 2 = ["ר'", "יהודה"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 64).take 1 = ["ר\"א"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 7).take 6 = ["מדיחים", "את", "העזרה", "שלא", "ברצון", "חכמים"] ∧
     (words.drop 16).take 5 = ["כוס", "היה", "ממלא", "מדם", "התערובת"] ∧
     (words.drop 27).take 4 = ["ולא", "הודו", "לו", "חכמים"]) ∧
    (approval317 true = "without approval" ∧ approval317 false = "disputed") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 44).take 12 = ["כל", "מי", "שאין", "לו", "מקום", "לתלות", "ולהפשיט", "מקלות", "דקים", "וחלקים", "היו", "שם"] ∧
     (words.drop 64).take 3 = ["ר\"א", "אומר", "י\"ד"]) ∧
    (support317 false s = "hands" ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TheCourtyardAndTheShoulderSupports
