import VerifiedTalmud.Catalog
/-! 30b:9–10. The first flag marks the slaughter of its mother and the second his view. Even at five years old and plowing, the mother’s slaughter renders it permitted. Ze’iri reports in Rabbi Ḥanina’s name that the halakha follows Rabbi Shimon Shezuri on that mishna. Rabbi Ḥanina is taken as Rabbi Ḥanina bar Ḥama, Ze’iri’s usual source. -/
namespace Talmud.FiveYearOldPlowingCalf
open Catalog

def paragraph9 : List String := ["אלא", "אהא", "ר\"ש", "שזורי", "אומר", "אפי'", "בן", "חמש", "שנים", "וחורש", "בשדה", "שחיטת", "אמו", "מטהרתו"]
def paragraph10 : List String := ["הא", "איתמר", "עלה", "זעירי", "א\"ר", "חנינא", "הלכה", "כר\"ש", "שזורי", "ואם", "איתא", "הוא", "נמי", "לימא"]

def words : List String := paragraph9 ++ paragraph10
abbrev purifiedBySlaughter (motherSlaughtered shezuriView : Bool) := motherSlaughtered && shezuriView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-shezuri» then decide ((words.drop 3).take 1 = ["שזורי"]) else
  if p = «zeiri» then decide ((words.drop 17).take 1 = ["זעירי"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 19).take 1 = ["חנינא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-shimon-shezuri» = true ∧
     inPassage «zeiri» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 5).take 6 = ["אפי'", "בן", "חמש", "שנים", "וחורש", "בשדה"]) ∧
    (purifiedBySlaughter true true = true ∧ purifiedBySlaughter false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-shimon-shezuri» = true ∧
     inPassage «zeiri» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 14).take 4 = ["הא", "איתמר", "עלה", "זעירי"]) ∧
    (purifiedBySlaughter m true = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.FiveYearOldPlowingCalf
