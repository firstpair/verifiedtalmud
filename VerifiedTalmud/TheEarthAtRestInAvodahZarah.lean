import VerifiedTalmud.Catalog
import VerifiedTalmud.FearThenQuiet
/-! 3a:7. The twenty-one-word parallel with Shabbat extends through the question, before the spelling of “at first” differs. Both passages distinguish two stages. The name Ḥizkiya here is not assigned to the biblical king. Apply the earlier interval result to the ordering in this parallel. If its inclusive span has at most two positions, the quiet immediately follows the fear. -/
namespace Talmud.TheEarthAtRestInAvodahZarah
open Catalog

def words : List String := ["והיינו", "דאמר", "חזקיה", "מאי", "דכתיב", "(תהלים", "עו,", "ט)", "משמים", "השמעת", "דין", "ארץ", "יראה", "ושקטה", "אם", "יראה", "למה", "שקטה", "ואם", "שקטה", "למה", "יראה", "אלא", "בתחלה", "יראה", "ולבסוף", "שקטה"]

open FearThenQuiet

theorem textualCase (f q : Nat) :
    ((words.drop 11).take 11 = ["ארץ", "יראה", "ושקטה", "אם", "יראה", "למה", "שקטה", "ואם", "שקטה", "למה", "יראה"]) ∧
    ((words.drop 2).take 21 = (FearThenQuiet.words.drop 1).take 21 ∧ (reading f q → f ≠ q ∧ ¬ reading q f)) := by
  refine ⟨by decide, ?_⟩
  exact ⟨by decide,(FearThenQuiet.textualCase f q).2⟩

theorem consequence (f q : Nat) :
    ((words.drop 22).take 5 = ["אלא", "בתחלה", "יראה", "ולבסוף", "שקטה"]) ∧
    (reading f q → q + 1 - f ≤ 2 → q = f+1) := by
  refine ⟨by decide, ?_⟩
  intro h k
  obtain ⟨h1,h2⟩ := (FearThenQuiet.consequence f q).2 h
  exact h2.mp (by omega)

end Talmud.TheEarthAtRestInAvodahZarah
