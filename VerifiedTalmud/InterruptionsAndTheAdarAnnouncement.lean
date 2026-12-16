import VerifiedTalmud.Catalog
/-! 29a:19–20. New Moons takes the first two words. Five more single-word entries complete the list of occasions that interrupt the regular readings. The Gemara opens its separate citation with the first of Adar. The announcement concerns the shekels and does not itself specify a day for payment. -/
namespace Talmud.InterruptionsAndTheAdarAnnouncement
open Catalog

def paragraph19 : List String := ["לכל", "מפסיקין", "בראשי", "חדשים", "בחנוכה", "ובפורים", "בתעניות", "ובמעמדות", "וביוה\"כ:"]
def paragraph20 : List String := ["גמ׳", "תנן", "התם", "באחד", "באדר", "משמיעין", "על", "השקלים"]

def words : List String := paragraph19 ++ paragraph20
abbrev occasions177 := paragraph19.drop 2
abbrev announcement177 := paragraph20.drop 3

theorem textualCase  :
    ((words.drop 0).take 9 = ["לכל", "מפסיקין", "בראשי", "חדשים", "בחנוכה", "ובפורים", "בתעניות", "ובמעמדות", "וביוה\"כ:"]) ∧
    (occasions177.take 2 = ["בראשי","חדשים"] ∧ (occasions177.drop 2).length = 5) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 5 = ["באחד", "באדר", "משמיעין", "על", "השקלים"]) ∧
    (announcement177.take 2 = ["באחד","באדר"] ∧ announcement177.drop 2 = ["משמיעין","על","השקלים"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.InterruptionsAndTheAdarAnnouncement
