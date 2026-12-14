import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 108a:2–3. The question stays open under a view whose reason covers bone but need not cover salt. Rava of Parzakya is the catalog’s Rava of Parzika. Bone is of the same kind as the flesh; salt is not of the pigeon’s kind. -/
namespace Talmud.DilemmaUnderBothMasters
open Catalog

def paragraph2 : List String := ["א\"ל", "רבא", "מפרזקיא", "לרב", "אשי", "לאו", "היינו", "פלוגתייהו", "דר'", "יוחנן", "ור\"ל", "תיבעי", "לרבי", "יוחנן", "ותיבעי", "לר\"ל"]
def paragraph3 : List String := ["תיבעי", "לר'", "יוחנן", "ע\"כ", "לא", "קאמר", "ר'", "יוחנן", "התם", "אלא", "עצם", "דמינא", "דבשר", "הוא", "אבל", "מלח", "דלאו", "מינא", "דבר", "יונה", "הוא", "לא", "תיבעי", "לר\"ל", "ע\"כ", "לא", "קאמר", "ר\"ל", "התם", "אלא", "דאי", "פריש", "מינה", "לאו", "מצוה", "לאסוקי", "אבל", "הכא", "דאי", "פריש", "מצוה", "לאסוקי", "לא", "או", "דלמא", "ל\"ש"]

def words : List String := paragraph2 ++ paragraph3
abbrev openUnder (reasonCoversBone reasonCoversSalt : Bool) : Bool := reasonCoversBone && !reasonCoversSalt

def inPassage (p : Person) : Bool :=
  if p = «rava-of-parzika» then decide ((words.drop 1).take 2 = ["רבא", "מפרזקיא"]) else
  if p = «rav-ashi» then decide ((words.drop 3).take 2 = ["לרב", "אשי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 9).take 1 = ["יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 43).take 1 = ["ר\"ל"]) else
  false

theorem textualCase  :
    (inPassage «rava-of-parzika» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 11).take 4 = ["תיבעי", "לרבי", "יוחנן", "ותיבעי"]) ∧
    (openUnder true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava-of-parzika» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 26).take 4 = ["עצם", "דמינא", "דבשר", "הוא"]) ∧
    (openUnder true true = false ∧ openUnder false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DilemmaUnderBothMasters
