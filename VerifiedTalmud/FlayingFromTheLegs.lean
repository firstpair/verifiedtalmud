import VerifiedTalmud.Catalog
/-! 123a:7. The flag marks full flaying. Rabbi Yoḥanan ben Nuri says the neck hide is not connected. The flag marks the neck. The Rabbis say it is connected until the whole hide is removed. -/
namespace Talmud.FlayingFromTheLegs
open Catalog

def words : List String := ["המרגיל", "כולו", "חבור", "לטומאה", "ליטמא", "ולטמא", "עור", "שעל", "הצואר", "רבי", "יוחנן", "בן", "נורי", "אומר", "אינו", "חבור", "וחכ\"א", "חבור", "עד", "שיפשיט", "את", "כולו:"]

abbrev connected (nuriView neck fullyFlayed : Bool) : Bool := if nuriView then !neck && !fullyFlayed else !fullyFlayed
abbrev dissenter : Person := «rabbi-yohanan-b-nuri»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yohanan-b-nuri» then decide ((words.drop 9).take 4 = ["רבי", "יוחנן", "בן", "נורי"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-yohanan-b-nuri» = true ∧
     (words.drop 9).take 7 = ["רבי", "יוחנן", "בן", "נורי", "אומר", "אינו", "חבור"]) ∧
    (dissenter = «rabbi-yohanan-b-nuri» ∧ connected true true f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (n : Bool) :
    (inPassage «rabbi-yohanan-b-nuri» = true ∧
     (words.drop 16).take 5 = ["וחכ\"א", "חבור", "עד", "שיפשיט", "את"]) ∧
    (connected false n false = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.FlayingFromTheLegs
