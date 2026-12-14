import VerifiedTalmud.Catalog
/-! 41a:3–4. The first flag marks that the radish is the primary food, the second Rabbi Yehuda’s view. The baraita speaks of a radish that is primary, so its blessing exempts the secondary olive. The flags are as before. Rabbi Yehuda blesses over the olive because it is one of the seven species. -/
namespace Talmud.RadishAndOlive
open Catalog

def paragraph3 : List String := ["מיתיבי", "היו", "לפניו", "צנון", "וזית", "מברך", "על", "הצנון", "ופוטר", "את", "הזית", "הב\"ע", "כשהצנון", "עיקר"]
def paragraph4 : List String := ["אי", "הכי", "אימא", "סיפא", "ר'", "יהודה", "אומר", "מברך", "על", "הזית", "שהזית", "ממין", "שבעה", "לית", "ליה", "לר'", "יהודה", "הא", "דתנן", "כל", "שהוא", "עיקר", "ועמו", "טפלה", "מברך", "על", "העיקר", "ופוטר", "את", "הטפלה", "וכי", "תימא", "ה\"נ", "דלית", "ליה", "והתניא", "רבי", "יהודה", "אומר", "אם", "מחמת", "צנון", "בא", "הזית", "מברך", "על", "הצנון", "ופוטר", "את", "הזית"]

def words : List String := paragraph3 ++ paragraph4
abbrev blessesOlive (radishPrimary yehudaView : Bool) := yehudaView || !radishPrimary

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 18).take 3 = ["ר'", "יהודה", "אומר"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 11).take 3 = ["הב\"ע", "כשהצנון", "עיקר"]) ∧
    (blessesOlive true false = false ∧ blessesOlive false y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 24).take 3 = ["שהזית", "ממין", "שבעה"]) ∧
    (blessesOlive r true = true ∧ blessesOlive true false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.RadishAndOlive
