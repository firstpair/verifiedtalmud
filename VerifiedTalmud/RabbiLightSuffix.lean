import VerifiedTalmud.Catalog
/-! 2b:13–14. Compare the prefixed expression for the beacon date with the one in Rabbi’s ruling about service through the night. Strip the leading lamed in the service expression. The final he remains in the wording of the reply. -/
namespace Talmud.RabbiLightSuffix
open Catalog

def paragraph13 : List String := ["מיתיבי", "אין", "משיאין", "משואות", "אלא", "על", "החדש", "שנראה", "בזמנו", "לקדשו", "ואימתי", "משיאין", "משואות", "לאור", "עבורו", "אלמא", "אור", "אורתא", "הוא", "ש\"מ"]
def paragraph14 : List String := ["מיתיבי", "היה", "עומד", "כל", "הלילה", "ומקריב", "על", "המזבח", "לאורה", "טעון", "קידוש", "ידים", "ורגלים", "דברי", "רבי", "אורה", "שאני:"]

def words : List String := paragraph13 ++ paragraph14
def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def beacon := letters (words.getD 13 "")
def service := letters (words.getD 28 "")

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 34).take 1 = ["רבי"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     (words.drop 13).take 6 = ["לאור", "עבורו", "אלמא", "אור", "אורתא", "הוא"] ∧
     (words.drop 28).take 5 = ["לאורה", "טעון", "קידוש", "ידים", "ורגלים"]) ∧
    (service = beacon ++ letters "ה" ∧ service ≠ beacon) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabi» = true ∧
     (words.drop 33).take 4 = ["דברי", "רבי", "אורה", "שאני:"]) ∧
    (service.drop 1 = letters (words.getD 35 "") ∧ beacon.drop 1 ≠ service.drop 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RabbiLightSuffix
