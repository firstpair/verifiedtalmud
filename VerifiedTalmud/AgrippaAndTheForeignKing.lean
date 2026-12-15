import VerifiedTalmud.Catalog
/-! 41b:6. The flag marks that they flattered Agrippa. A tanna taught in the name of Rabbi Natan that at that moment the Jewish people became liable to destruction for flattering Agrippa. The flags mark that the verse speaks of a foreign king and that Agrippa read it at the assembly. When he reached “You may not set a foreigner over you” the flattery followed. -/
namespace Talmud.AgrippaAndTheForeignKing
open Catalog

def words : List String := ["וכשהגיע", "ללא", "תוכל", "לתת", "תנא", "משמיה", "דרבי", "נתן", "באותה", "שעה", "נתחייבו", "שונאי", "ישראל", "כלייה", "שהחניפו", "לו", "לאגריפס"]

abbrev flattered (p : Person) (king : Person) (flattery : Bool) : Bool := decide (p = «rabbi-natan-habavli») && decide (king = «agrippa») && flattery
abbrev verseReached (foreignKing reading : Bool) : Bool := foreignKing && reading

def inPassage (p : Person) : Bool :=
  if p = «rabbi-natan-habavli» then decide ((words.drop 7).take 1 = ["נתן"]) else
  if p = «agrippa» then decide ((words.drop 16).take 1 = ["לאגריפס"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-natan-habavli» = true ∧
     inPassage «agrippa» = true ∧
     (words.drop 8).take 9 = ["באותה", "שעה", "נתחייבו", "שונאי", "ישראל", "כלייה", "שהחניפו", "לו", "לאגריפס"]) ∧
    (flattered «rabbi-natan-habavli» «agrippa» f = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (k r : Bool) :
    (inPassage «rabbi-natan-habavli» = true ∧
     inPassage «agrippa» = true ∧
     (words.drop 0).take 4 = ["וכשהגיע", "ללא", "תוכל", "לתת"]) ∧
    (verseReached k r = true ↔ k = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases r <;> decide

end Talmud.AgrippaAndTheForeignKing
