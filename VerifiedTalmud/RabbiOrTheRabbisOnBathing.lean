import VerifiedTalmud.Catalog
/-! 18b:12. The first flag marks the mishna, the second the latter clause of the baraita. On the first answer the first clause of Rabbi’s baraita is about a Festival and the latter about Shabbat, while the whole mishna is about a Festival. The first flag marks attributing the mishna to Rabbi (Rabbi Yehuda HaNasi), the second dividing his baraita between Festival and Shabbat. The mishna may follow Rabbi only if the baraita is divided; attributed to the Rabbis no division is needed. -/
namespace Talmud.RabbiOrTheRabbisOnBathing
open Catalog

def words : List String := ["איבעית", "אימא", "רבי", "איבעית", "אימא", "רבנן", "אי", "בעית", "אימא", "רבי", "רישא", "דברייתא", "ביום", "טוב", "וסיפא", "בשבת", "וכולה", "מתניתין", "ביו\"ט"]

abbrev yomTovClause (inMishna latterClause : Bool) : Bool := inMishna || !latterClause
abbrev consistent (rabbi splitBaraita : Bool) : Bool := !rabbi || splitBaraita

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 8).take 3 = ["אימא", "רבי", "רישא"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 10).take 6 = ["רישא", "דברייתא", "ביום", "טוב", "וסיפא", "בשבת"]) ∧
    (yomTovClause false false = true ∧ yomTovClause false true = false ∧ yomTovClause true l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 0).take 6 = ["איבעית", "אימא", "רבי", "איבעית", "אימא", "רבנן"]) ∧
    (consistent true false = false ∧ consistent true true = true ∧ consistent false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.RabbiOrTheRabbisOnBathing
