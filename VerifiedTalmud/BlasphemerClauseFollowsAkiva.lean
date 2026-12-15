import VerifiedTalmud.Catalog
/-! 3a:13. The flags mark that the latter clause follows Rabbi Akiva and that the mishna has a single author. The blasphemer clause is established as Rabbi Akiva’s. Same flags. If one author wrote the mishna, the first clause too is Rabbi Akiva’s; without the latter clause’s attribution nothing follows. -/
namespace Talmud.BlasphemerClauseFollowsAkiva
open Catalog

def words : List String := ["והא", "מדקתני", "מגדף", "בסיפיה", "ומוקמינן", "לה", "כר\"ע", "רישא", "נמי", "ר'", "עקיבא"]

abbrev authorOfFirstClause (latterIsAkiva oneAuthor : Bool) : Bool := latterIsAkiva && oneAuthor

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 7).take 4 = ["רישא", "נמי", "ר'", "עקיבא"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 1).take 6 = ["מדקתני", "מגדף", "בסיפיה", "ומוקמינן", "לה", "כר\"ע"]) ∧
    (authorOfFirstClause true o = o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (l o : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 7).take 4 = ["רישא", "נמי", "ר'", "עקיבא"]) ∧
    (authorOfFirstClause false o = false ∧ authorOfFirstClause l false = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases o <;> decide

end Talmud.BlasphemerClauseFollowsAkiva
