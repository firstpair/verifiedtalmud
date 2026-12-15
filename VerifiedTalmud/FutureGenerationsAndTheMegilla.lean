import VerifiedTalmud.Catalog
/-! 39a:9–10. Future generations and future converts too, from “and with him who is not here”. The flags mark presence at Sinai and belonging to a later generation. Yes, from “they ordained and took upon themselves”: they ordained what they had already accepted. The flags mark a mitzva given at Sinai and one instituted later. -/
namespace Talmud.FutureGenerationsAndTheMegilla
open Catalog

def paragraph9 : List String := ["כי", "את", "אשר", "ישנו", "פה", "אין", "לי", "אלא", "אותן", "העומדין", "על", "הר", "סיני", "דורות", "הבאים", "וגרים", "העתידין", "להתגייר", "מנין", "ת\"ל", "(דברים", "כט,", "יד)", "ואת", "אשר", "איננו"]
def paragraph10 : List String := ["ואין", "לי", "אלא", "מצוה", "שקיבלו", "עליהם", "מהר", "סיני", "מצות", "העתידות", "להתחדש", "כגון", "מקרא", "מגילה", "מנין", "ת\"ל", "(אסתר", "ט,", "כז)", "קימו", "וקבלו", "קיימו", "מה", "שקבלו", "כבר"]

def words : List String := paragraph9 ++ paragraph10
abbrev bound (atSinai futureGeneration : Bool) : Bool := atSinai || futureGeneration
abbrev includedMitzva (fromSinai laterRabbinic : Bool) : Bool := fromSinai || laterRabbinic

theorem textualCase (f : Bool) :
    ((words.drop 13).take 6 = ["דורות", "הבאים", "וגרים", "העתידין", "להתגייר", "מנין"]) ∧
    (bound false f = f ∧ bound true f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (l : Bool) :
    ((words.drop 34).take 7 = ["מצות", "העתידות", "להתחדש", "כגון", "מקרא", "מגילה", "מנין"]) ∧
    (includedMitzva false l = l ∧ includedMitzva true l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.FutureGenerationsAndTheMegilla
