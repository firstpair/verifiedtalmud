import VerifiedTalmud.Catalog
/-! 12a:9. Helbo identifies the departing watch as speaker and the incoming watch as recipient. One blessing names four gifts, love, brotherhood, peace and friendship. -/
namespace Talmud.HelboAndTheBlessingBetweenWatches
open Catalog

def words : List String := ["ובשבת", "מוסיפין", "ברכה", "אחת", "למשמר", "היוצא.", "מאי", "ברכה", "אחת", "א\"ר", "חלבו", "משמר", "היוצא", "אומר", "למשמר", "הנכנס", "מי", "ששכן", "את", "שמו", "בבית", "הזה", "הוא", "ישכין", "ביניכם", "אהבה", "ואחוה", "ושלום", "וריעות:"]

abbrev direction133 := (words.drop 11).take 5
abbrev gifts133 := words.drop 25

def inPassage (p : Person) : Bool :=
  if p = «rabbi-helbo» then decide ((words.drop 9).take 2 = ["א\"ר", "חלבו"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-helbo» = true ∧
     (words.drop 9).take 2 = ["א\"ר", "חלבו"] ∧
     (words.drop 11).take 5 = ["משמר", "היוצא", "אומר", "למשמר", "הנכנס"]) ∧
    (direction133.take 2 = ["משמר","היוצא"] ∧ direction133.drop 2 = ["אומר","למשמר","הנכנס"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-helbo» = true ∧
     (words.drop 22).take 7 = ["הוא", "ישכין", "ביניכם", "אהבה", "ואחוה", "ושלום", "וריעות:"]) ∧
    (gifts133 = ["אהבה","ואחוה","ושלום","וריעות:"] ∧ gifts133.length = 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HelboAndTheBlessingBetweenWatches
