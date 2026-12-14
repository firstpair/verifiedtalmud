import VerifiedTalmud.Catalog
/-! 97b:11. The first flag marks a pot that is permitted. The udder itself stays forbidden. It forbids the pot it falls into. The exception for a pot large enough to annul it is the translation’s gloss, not the Hebrew. -/
namespace Talmud.UdderItselfForbidden
open Catalog

def words : List String := ["אמר", "רבי", "יצחק", "בריה", "דרב", "משרשיא", "וכחל", "עצמו", "אסור", "ואי", "נפל", "לקדרה", "אחרת", "אוסר"]

abbrev udderEaten (potPermitted udderBarred : Bool) := potPermitted && !udderBarred
abbrev forbidsSecond (fell annulled : Bool) := fell && !annulled

def inPassage (p : Person) : Bool :=
  if p = «rav-yitzhak-b-rav-mesharshiyya» then decide ((words.drop 2).take 4 = ["יצחק", "בריה", "דרב", "משרשיא"]) else
  false

theorem textualCase (p b : Bool) :
    (inPassage «rav-yitzhak-b-rav-mesharshiyya» = true ∧
     (words.drop 6).take 3 = ["וכחל", "עצמו", "אסור"]) ∧
    (udderEaten p b = true ↔ p = true ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases b <;> decide

theorem consequence (f a : Bool) :
    (inPassage «rav-yitzhak-b-rav-mesharshiyya» = true ∧
     (words.drop 9).take 5 = ["ואי", "נפל", "לקדרה", "אחרת", "אוסר"]) ∧
    (forbidsSecond f a = true ↔ f = true ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases a <;> decide

end Talmud.UdderItselfForbidden
