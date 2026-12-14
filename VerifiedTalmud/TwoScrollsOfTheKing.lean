import VerifiedTalmud.Catalog
/-! 22a:6–7. One that goes out and comes in with him, and one kept in his treasury. He reads it of one who prays, as Rav Ḥana bar Bizna reports, so it is not available to teach the scroll worn on the arm. Rabbi Shimon Ḥasida, the source of the report, appears only as an abbreviation. -/
namespace Talmud.TwoScrollsOfTheKing
open Catalog

def paragraph6 : List String := ["אלא", "מה", "אני", "מקיים", "את", "משנה", "התורה", "הזאת", "לשתי", "תורות", "אחת", "שיוצאה", "ונכנסת", "עמו", "ואחת", "שמונחת", "לו", "בבית", "גנזיו", "אותה", "שיוצאה", "ונכנסת", "עמו", "עושה", "אותה", "כמין", "קמיע", "ותולה", "בזרועו", "שנאמר", "(תהלים", "טז,", "ח)", "שויתי", "ה'", "לנגדי", "תמיד"]
def paragraph7 : List String := ["ואידך", "האי", "שויתי", "מאי", "דריש", "ביה", "ההוא", "מיבעי", "ליה", "כדרב", "חנה", "בר", "ביזנא", "דאמר", "רב", "חנה", "בר", "ביזנא", "אר\"ש", "חסידא", "המתפלל", "צריך", "שיראה", "עצמו", "כאילו", "שכינה", "כנגדו", "שנאמר", "שויתי", "ה'", "לנגדי", "תמיד"]

def words : List String := paragraph6 ++ paragraph7
abbrev derivesAmulet (holdsTwoScrolls readsVerseOfPrayer : Bool) := holdsTwoScrolls && !readsVerseOfPrayer

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chana-b-bizna» then decide ((words.drop 47).take 3 = ["חנה", "בר", "ביזנא"]) else
  false

theorem textualCase (carried stored : Nat) :
    (inPassage «rabbi-chana-b-bizna» = true ∧
     (words.drop 10).take 9 = ["אחת", "שיוצאה", "ונכנסת", "עמו", "ואחת", "שמונחת", "לו", "בבית", "גנזיו"]) ∧
    (carried = 1 → stored = 1 → carried + stored = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (t : Bool) :
    (inPassage «rabbi-chana-b-bizna» = true ∧
     (words.drop 57).take 7 = ["המתפלל", "צריך", "שיראה", "עצמו", "כאילו", "שכינה", "כנגדו"]) ∧
    (derivesAmulet t true = false ∧ (derivesAmulet t false = true ↔ t = true)) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TwoScrollsOfTheKing
