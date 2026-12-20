import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.HeavenlyVoice
/-! 33a:8. Attach the ruler only to the announcement about the decrees. Keep the two high priests as hearers in the order supplied by Sotah 33a. The second account names Gaskalgas. Use adjacency to the closing record of the hour as a textual observation. Only the last of the two reports in this ordering concerns the ruler. -/
namespace Talmud.TheTwoReportsInSotah
open Catalog

def words : List String := ["ואין", "מלאכי", "השרת", "מכירין", "בלשון", "ארמי", "והתניא", "יוחנן", "כהן", "גדול", "שמע", "ב\"ק", "מבית", "קדש", "הקדשים", "שהוא", "אומר", "נצחו", "טליא", "דאזלו", "לאגחא", "קרבא", "לאנטוכיא", "ושוב", "מעשה", "בשמעון", "הצדיק", "ששמע", "בת", "קול", "מבית", "קדש", "הקדשים", "שהוא", "אומר", "בטילת", "עבידתא", "דאמר", "שנאה", "לאייתאה", "על", "היכלא", "ונהרג", "גסקלגס", "ובטלו", "גזירותיו", "וכתבו", "אותה", "שעה", "וכיוונו", "ובלשון", "ארמי", "היה", "אומר"]


open HeavenlyVoice
def subject (r : Person × News) : Option Person :=
  if r.2 = .decrees then some «gaskalgas» else none
def ruler := (words.drop 43).take 1
def cancellation := (words.drop 44).take 2

def inPassage (p : Person) : Bool :=
  if p = «yochanan-the-high-priest» then decide ((words.drop 7).take 3 = ["יוחנן", "כהן", "גדול"]) else
  if p = «shimon-hatzaddik» then decide ((words.drop 25).take 2 = ["בשמעון", "הצדיק"]) else
  if p = «gaskalgas» then decide ((words.drop 43).take 1 = ["גסקלגס"]) else
  false

theorem decreesAndVictory :
    (inPassage «shimon-hatzaddik» = true ∧
     inPassage «yochanan-the-high-priest» = true ∧
     inPassage «gaskalgas» = true ∧
     (words.drop 7).take 5 = ["יוחנן", "כהן", "גדול", "שמע", "ב\"ק"] ∧
     (words.drop 17).take 6 = ["נצחו", "טליא", "דאזלו", "לאגחא", "קרבא", "לאנטוכיא"] ∧
     (words.drop 25).take 5 = ["בשמעון", "הצדיק", "ששמע", "בת", "קול"] ∧
     (words.drop 42).take 4 = ["ונהרג", "גסקלגס", "ובטלו", "גזירותיו"]) ∧
    (east.map Prod.fst = [«yochanan-the-high-priest»,«shimon-hatzaddik»] ∧ east.map subject = [none,some «gaskalgas»]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem hearingAndRecording :
    (inPassage «shimon-hatzaddik» = true ∧
     inPassage «gaskalgas» = true ∧
     (words.drop 25).take 5 = ["בשמעון", "הצדיק", "ששמע", "בת", "קול"] ∧
     (words.drop 42).take 8 = ["ונהרג", "גסקלגס", "ובטלו", "גזירותיו", "וכתבו", "אותה", "שעה", "וכיוונו"]) ∧
    (east.getLast? = some («shimon-hatzaddik»,News.decrees) ∧ (east.getLast?.bind subject) = some «gaskalgas» ∧ (east.head?.bind subject) = none) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheTwoReportsInSotah
