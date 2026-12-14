import VerifiedTalmud.Catalog
/-! 57a:3. A true flag means the dreamer finished the prayer. The qualification limits the good sign to an unfinished prayer. The teaching of Rabbi Eliezer the Great about phylacteries of the head precedes this statement and is not modeled. -/
namespace Talmud.PrayerDreamUnfinished
open Catalog

def words : List String := ["המניח", "תפילין", "בחלום", "יצפה", "לגדולה", "שנאמר", "(דברים", "כח,", "י)", "וראו", "כל", "עמי", "הארץ", "כי", "שם", "י\"י", "נקרא", "עליך", "וגו'", "ותניא", "רבי", "אליעזר", "הגדול", "אומר", "אלו", "תפילין", "שבראש", "המתפלל", "בחלום", "סימן", "יפה", "לו", "וה\"מ", "דלא", "סיים"]

abbrev goodSign (finished : Bool) := !finished

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 21).take 2 = ["אליעזר", "הגדול"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 27).take 5 = ["המתפלל", "בחלום", "סימן", "יפה", "לו"] ∧
     (words.drop 33).take 2 = ["דלא", "סיים"]) ∧
    (goodSign f = true ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 24).take 3 = ["אלו", "תפילין", "שבראש"]) ∧
    (goodSign a ≠ goodSign b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.PrayerDreamUnfinished
