import VerifiedTalmud.Catalog
/-! 117b:11. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.SowingWithHusks
open Catalog

def words : List String := ["שומרים", "לטומאה", "קלה", "מנלן", "דתנא", "דבי", "רבי", "ישמעאל", "(ויקרא", "יא,", "לז)", "על", "כל", "זרע", "זרוע", "כדרך", "שבני", "אדם", "מוציאין", "לזריעה", "חטה", "בקליפתה", "ושעורה", "בקליפתה", "ועדשים", "בקליפתן"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rabbi-yishmael-b-elisha» then atWords ["רבי", "ישמעאל"] else
  []

theorem premise :
    witness «rabbi-yishmael-b-elisha» = [6] ∧
    atWords ["על", "כל", "זרע", "זרוע"] = [11] ∧
    atWords ["כדרך", "שבני", "אדם", "מוציאין", "לזריעה"] = [15] := by decide

theorem analysis :
    witness «rabbi-yishmael-b-elisha» = [6] ∧
    atWords ["חטה", "בקליפתה"] = [20] ∧
    atWords ["ושעורה", "בקליפתה"] = [22] ∧
    atWords ["ועדשים", "בקליפתן"] = [24] := by decide

end Talmud.SowingWithHusks
