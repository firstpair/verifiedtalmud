import VerifiedTalmud.Catalog
/-! 3b:6. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.TwoNaziriteProhibitions
open Catalog

def words : List String := ["אלא", "בל", "יחל", "דנזירות", "היכי", "משכחת", "לה", "כיון", "דאמר", "הריני", "נזיר", "הוה", "ליה", "נזיר", "אכל", "קם", "ליה", "בבל", "יאכל", "שתה", "קם", "ליה", "בבל", "ישתה", "אמר", "רבא", "לעבור", "עליו", "בשנים"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rava» then atWords ["רבא"] else
  []

theorem premise :
    witness «rava» = [25] ∧
    atWords ["אכל", "קם", "ליה", "בבל", "יאכל"] = [14] ∧
    atWords ["שתה", "קם", "ליה", "בבל", "ישתה"] = [19] := by decide

theorem analysis :
    witness «rava» = [25] ∧
    atWords ["בל", "יחל", "דנזירות"] = [1] ∧
    atWords ["לעבור", "עליו", "בשנים"] = [26] := by decide

end Talmud.TwoNaziriteProhibitions
