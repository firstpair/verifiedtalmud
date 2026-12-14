import VerifiedTalmud.Catalog
/-! 6b:8–11. Yes, since the Torah fixes the valuation. The first flag marks one condemned, the second his view. Rabbi Yose adds that such a man may vow and valuate others. The condemned man’s valuation is void, from “none devoted of men shall be ransomed”. -/
namespace Talmud.ValuationOfOneGoingToBeExecuted
open Catalog

def paragraph8 : List String := ["מתני׳", "הגוסס", "והיוצא", "ליהרג", "לא", "נידר", "ולא", "נערך", "ר'", "חנינא", "בן", "עקביא", "אומר", "נערך", "מפני", "שדמיו", "קצובין", "רבי", "יוסי", "אומר", "דנודר", "ומעריך", "ומקדיש", "ואם", "הזיק", "חייב:"]
def paragraph9 : List String := ["גמ׳", "בשלמא", "גוסס", "לא", "נידר", "דלאו", "בר", "דמים", "הוא", "ולא", "נערך", "דלאו", "בר", "העמדה", "והערכה", "הוא", "אלא", "יוצא", "ליהרג", "בשלמא", "לא", "נידר", "דלאו", "בר", "דמים", "הוא", "אלא", "לא", "נערך", "אמאי", "לא"]
def paragraph10 : List String := ["דתניא", "מנין", "היוצא", "ליהרג", "ואמר", "ערכי", "עלי", "שלא", "אמר", "כלום", "ת\"ל", "(ויקרא", "כז,", "כח)", "כל", "חרם", "לא", "יפדה", "יכול", "אפילו", "קודם", "שנגמר", "דינו", "תלמוד", "לומר", "(ויקרא", "כז,", "כט)", "מן", "האדם", "ולא", "כל", "האדם"]
def paragraph11 : List String := ["ולרבי", "חנינא", "בן", "עקביא", "דאמר", "נערך", "מפני", "שדמיו", "קצובין", "האי", "כל", "חרם", "מאי", "עביד", "ליה"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11
abbrev valuated (condemned followsAkavya : Bool) := !condemned || followsAkavya

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hananyah-b-akabia» then decide ((words.drop 9).take 4 = ["חנינא", "בן", "עקביא", "אומר"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 17).take 3 = ["רבי", "יוסי", "אומר"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-hananyah-b-akabia» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 13).take 4 = ["נערך", "מפני", "שדמיו", "קצובין"]) ∧
    (valuated true true = true ∧ valuated false a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (c a : Bool) :
    (inPassage «rabbi-hananyah-b-akabia» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 85).take 5 = ["מן", "האדם", "ולא", "כל", "האדם"]) ∧
    (valuated true false = false ∧ (valuated c a = false ↔ (c = true ∧ a = false))) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases a <;> decide

end Talmud.ValuationOfOneGoingToBeExecuted
