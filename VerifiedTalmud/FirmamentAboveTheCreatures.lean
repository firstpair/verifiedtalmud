import VerifiedTalmud.Catalog
/-! 13a:1. The seven firmaments are listed just before this paragraph; Rav Aḥa bar Ya’akov adds one more, above the heads of the creatures, from Ezekiel 1:22, making eight. The first flag marks that light is said of the inner houses, the second that darkness is said of the outer ones. Each verse speaks of a different region, so both hold. -/
namespace Talmud.FirmamentAboveTheCreatures
open Catalog

def words : List String := ["בבתי", "גואי", "הא", "בבתי", "בראי", "ואמר", "רב", "אחא", "בר", "יעקב", "עוד", "רקיע", "אחד", "יש", "למעלה", "מראשי", "החיות", "דכתיב", "(יחזקאל", "א,", "כב)", "ודמות", "על", "ראשי", "החיה", "רקיע", "כעין", "הקרח", "הנורא"]

abbrev firmaments (listed extra : Nat) : Nat := listed + extra
abbrev reconciled (innerLight outerDark : Bool) : Bool := innerLight && outerDark

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-yaakov» then decide ((words.drop 6).take 4 = ["רב", "אחא", "בר", "יעקב"]) else
  false

theorem textualCase (e : Nat) :
    (inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 10).take 5 = ["עוד", "רקיע", "אחד", "יש", "למעלה"]) ∧
    (e = 1 → firmaments 7 e = 8) := by
  refine ⟨by decide, ?_⟩
  unfold firmaments
  omega

theorem consequence (o : Bool) :
    (inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 2).take 3 = ["הא", "בבתי", "בראי"]) ∧
    (reconciled true o = o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.FirmamentAboveTheCreatures
