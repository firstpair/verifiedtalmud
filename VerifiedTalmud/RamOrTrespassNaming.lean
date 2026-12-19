import VerifiedTalmud.Catalog
/-! 27a:1–2. The flag says whether the ram is accounted. His trespass. -/
namespace Talmud.RamOrTrespassNaming
open Catalog

def paragraph1 : List String := ["סיפא", "קרי", "ליה", "למעילתו", "איל", "אשם"]
def paragraph2 : List String := ["רישא", "דהוה", "ליה", "איל", "רובן", "קרן", "וחומשו", "קרו", "ליה", "למעילתו", "גזילו", "סיפא", "דלא", "הוי", "איל", "רובן", "קרן", "וחומש", "קרי", "ליה", "איל", "אשם", "מעילתו", "ויביא", "עמה", "סלע", "וחומשה"]

def words : List String := paragraph1 ++ paragraph2
abbrev name3478 (ramAccounted : Bool) : String := if ramAccounted then "his trespass" else "the ram of guilt"

theorem textualCase  :
    ((words.drop 0).take 6 = ["סיפא", "קרי", "ליה", "למעילתו", "איל", "אשם"]) ∧
    (name3478 false = "the ram of guilt") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 11 = ["רישא", "דהוה", "ליה", "איל", "רובן", "קרן", "וחומשו", "קרו", "ליה", "למעילתו", "גזילו"]) ∧
    (name3478 true = "his trespass") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RamOrTrespassNaming
