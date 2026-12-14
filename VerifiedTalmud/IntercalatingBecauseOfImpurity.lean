import VerifiedTalmud.Catalog
/-! 12b:3. The second flag marks that the public is impure at the time of the Paschal offering. The Gemara infers from his ruling that Rabbi Yehuda regards impurity as overridden and not permitted. -/
namespace Talmud.IntercalatingBecauseOfImpurity
open Catalog

def words : List String := ["אמר", "מר", "רבי", "יהודה", "אומר", "מעברין", "אלמא", "אית", "ליה", "לרבי", "יהודה", "טומאה", "דחויה", "היא", "בציבור"]

abbrev intercalates (merelyOverridden publicImpure : Bool) := merelyOverridden && publicImpure

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 2).take 4 = ["רבי", "יהודה", "אומר", "מעברין"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 2).take 4 = ["רבי", "יהודה", "אומר", "מעברין"]) ∧
    (intercalates true p = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 11).take 4 = ["טומאה", "דחויה", "היא", "בציבור"]) ∧
    (intercalates false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.IntercalatingBecauseOfImpurity
