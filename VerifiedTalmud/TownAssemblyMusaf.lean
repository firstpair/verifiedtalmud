import VerifiedTalmud.Catalog
/-! 30a:17. A true flag means the place has a town assembly. Rabbi Yehuda speaks in the name of Rabbi Elazar ben Azarya. This models the report in his name, not the Sages’ view. -/
namespace Talmud.TownAssemblyMusaf
open Catalog

def words : List String := ["מתני׳", "ר'", "אלעזר", "בן", "עזריה", "אומר", "אין", "תפלת", "המוספין", "אלא", "בחבר", "עיר", "וחכ\"א", "בחבר", "עיר", "ושלא", "בחבר", "עיר", "ר'", "יהודה", "אומר", "משמו", "כל", "מקום", "שיש", "שם", "חבר", "עיר", "יחיד", "פטור", "מתפלת", "המוספין:"]

abbrev individualExempt (assembly : Bool) := assembly

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-azaryah» then decide ((words.drop 2).take 3 = ["אלעזר", "בן", "עזריה"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 19).take 1 = ["יהודה"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-elazar-b-azaryah» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 22).take 10 = ["כל", "מקום", "שיש", "שם", "חבר", "עיר", "יחיד", "פטור", "מתפלת", "המוספין:"]) ∧
    (individualExempt a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-elazar-b-azaryah» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 6).take 6 = ["אין", "תפלת", "המוספין", "אלא", "בחבר", "עיר"]) ∧
    (individualExempt a ≠ individualExempt b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TownAssemblyMusaf
