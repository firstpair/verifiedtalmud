import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 63a:7. The second flag is the future time of which he speaks. Rabbi Elazar is taken as Rabbi Elazar ben Pedat. He says that trade is better even if the field were sown along its length. -/
namespace Talmud.NoTradeLowerThanLand
open Catalog

def words : List String := ["ואמר", "רבי", "אלעזר", "עתידים", "כל", "בעלי", "אומניות", "שיעמדו", "על", "הקרקע", "שנאמר", "(יחזקאל", "כז,", "כט)", "וירדו", "מאניותיהם", "כל", "תופשי", "משוט", "מלחים", "כל", "חובלי", "הים", "על", "הארץ", "יעמדו", "ואמר", "ר'", "אלעזר", "אין", "לך", "אומנות", "פחותה", "מן", "הקרקע", "שנאמר", "וירדו", "רבי", "אלעזר", "חזיא", "לההיא", "ארעא", "דשדי", "ביה", "כרבא", "לפותיא", "א\"ל", "אי", "תשדייה", "לאורכיך", "הפוכי", "בעיסקא", "טב", "מינך"]

abbrev worksLand (craftsman timeHasCome : Bool) := craftsman && timeHasCome
abbrev tradeBetter (_sownLengthwise turnsOverInTrade : Bool) := turnsOverInTrade

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 0).take 3 = ["ואמר", "רבי", "אלעזר"]) else
  false


def participant (p : Person) : Bool :=
  if p = «ezekiel» then decide ((words.drop 11).take 1 = ["(יחזקאל"]) else
  false

theorem textualCase (c : Bool) :
    (participant «ezekiel» = true) ∧
    ((inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 3).take 7 = ["עתידים", "כל", "בעלי", "אומניות", "שיעמדו", "על", "הקרקע"]) ∧
    (worksLand c true = true ↔ c = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (l : Bool) :
    (participant «ezekiel» = true) ∧
    ((inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 50).take 4 = ["הפוכי", "בעיסקא", "טב", "מינך"]) ∧
    (tradeBetter l true = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.NoTradeLowerThanLand
