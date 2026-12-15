import VerifiedTalmud.Catalog
/-! 87a:9. The phrase about the prominent people of Rome precedes the naming formula. The report concerns a family. The two closing tokens give bar Luyyanus. The text supplies a family designation rather than a separate named speaker. -/
namespace Talmud.TheFamilyNameInRome
open Catalog

def words : List String := ["אמר", "רבי", "יצחק", "עדיין", "שנה", "לאותה", "משפחה", "בין", "גדולי", "רומי", "וקוראין", "אותה", "משפחת", "בר", "לויאנוס:"]

abbrev familyName := (words.drop 13).take 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 1).take 2 = ["רבי", "יצחק"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 0).take 3 = ["אמר", "רבי", "יצחק"] ∧
     (words.drop 7).take 3 = ["בין", "גדולי", "רומי"]) ∧
    ((words.drop 7).take 3 = ["בין","גדולי","רומי"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 10).take 5 = ["וקוראין", "אותה", "משפחת", "בר", "לויאנוס:"]) ∧
    (familyName = ["בר","לויאנוס:"] ∧ words.drop 13 = familyName) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheFamilyNameInRome
