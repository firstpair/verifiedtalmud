import VerifiedTalmud.Catalog
/-! 40b:4. Encode the contrast of purposes for the flask of oil. Mild warming cannot excuse an additional cooking aim. Rabban Shimon ben Gamliel places warming the hand between the two applications. -/
namespace Talmud.OilByTheFireAndPurpose
open Catalog

def words : List String := ["ת\"ר", "מביא", "אדם", "קיתון", "מים", "ומניחו", "כנגד", "המדורה", "לא", "בשביל", "שיחמו", "אלא", "בשביל", "שתפיג", "צינתן", "ר'", "יהודה", "אומר", "מביאה", "אשה", "פך", "של", "שמן", "ומניחתו", "כנגד", "המדורה", "לא", "בשביל", "שיבשל", "אלא", "בשביל", "שיפשר", "רשב\"ג", "אומר", "אשה", "סכה", "ידה", "שמן", "ומחממתה", "כנגד", "המדורה", "וסכה", "לבנה", "קטן", "ואינה", "חוששת"]

abbrev purpose65 (mild cooking : Bool) := mild && !cooking

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 16).take 1 = ["יהודה"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 32).take 1 = ["רשב\"ג"]) else
  false

theorem textualCase (mild : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 20).take 12 = ["פך", "של", "שמן", "ומניחתו", "כנגד", "המדורה", "לא", "בשביל", "שיבשל", "אלא", "בשביל", "שיפשר"]) ∧
    (purpose65 mild true = false ∧ purpose65 true false = true) := by
  refine ⟨by decide, ?_⟩
  cases mild <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 34).take 10 = ["אשה", "סכה", "ידה", "שמן", "ומחממתה", "כנגד", "המדורה", "וסכה", "לבנה", "קטן"]) ∧
    (words.idxOf "ידה" < words.idxOf "ומחממתה" ∧ words.idxOf "ומחממתה" < words.idxOf "וסכה" ∧ words.idxOf "וסכה" < words.idxOf "לבנה" ∧ words.idxOf "לבנה" < words.length) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OilByTheFireAndPurpose
