import VerifiedTalmud.Catalog
/-! 7a:13. Flags: a bridegroom’s garland, a drum; both were banned. The Exilarch (left unnamed as a title) asked Rav Huna, who cites the mishna of Sotah. -/
namespace Talmud.BridegroomsGarlandsAfterVespasian
open Catalog

def words : List String := ["א\"ל", "ריש", "גלותא", "לרב", "הונא", "כלילא", "מנא", "לן", "דאסור", "א\"ל", "מדרבנן", "דתנן", "בפולמוס", "של", "אספסיינוס", "גזרו", "על", "עטרות", "חתנים", "ועל", "האירוס"]

abbrev bannedAfterWar (garland drum : Bool) : Bool := garland || drum
abbrev answeredBy (p : Person) : Bool := p = «rav-huna»

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 3).take 2 = ["לרב", "הונא"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 12).take 9 = ["בפולמוס", "של", "אספסיינוס", "גזרו", "על", "עטרות", "חתנים", "ועל", "האירוס"]) ∧
    (bannedAfterWar a b = true ↔ (a = true ∨ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence  :
    (inPassage «rav-huna» = true ∧
     (words.drop 9).take 3 = ["א\"ל", "מדרבנן", "דתנן"]) ∧
    (answeredBy «rav-huna» = true ∧ bannedAfterWar true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BridegroomsGarlandsAfterVespasian
