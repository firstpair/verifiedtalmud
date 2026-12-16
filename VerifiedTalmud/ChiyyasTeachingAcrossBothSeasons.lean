import VerifiedTalmud.Catalog
/-! 70a:11. The two seasons follow a single description of a habit in Rabbi Hiyya’s teaching. This is a textual observation about the historical passage. The relative clause describing enjoyment and the command about withdrawing the hand refer back to the same meal with different pronominal forms. -/
namespace Talmud.ChiyyasTeachingAcrossBothSeasons
open Catalog

def words : List String := ["תני", "ר'", "חייא", "הרוצה", "שלא", "יבא", "לידי", "חולי", "מעיים", "יהא", "רגיל", "בטיבול", "קיץ", "וחורף", "סעודתך", "שהנאתך", "ממנה", "משוך", "ידך", "הימנה", "ואל", "תשהה", "עצמך", "בשעה", "שאתה", "צריך", "לנקביך"]

abbrev seasons146 := (words.drop 12).take 2
abbrev second146 := (words.drop 14).take 6

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((words.drop 1).take 2 = ["ר'", "חייא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 0).take 3 = ["תני", "ר'", "חייא"] ∧
     (words.drop 9).take 5 = ["יהא", "רגיל", "בטיבול", "קיץ", "וחורף"]) ∧
    (seasons146 = ["קיץ","וחורף"] ∧ (words.filter (· == "בטיבול")).length = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 14).take 3 = ["סעודתך", "שהנאתך", "ממנה"] ∧
     (words.drop 17).take 3 = ["משוך", "ידך", "הימנה"]) ∧
    (second146.take 3 = ["סעודתך","שהנאתך","ממנה"] ∧ second146.drop 3 = ["משוך","ידך","הימנה"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ChiyyasTeachingAcrossBothSeasons
