import VerifiedTalmud.Catalog
/-! 14a:5–6. Gaps are counted in handbreadths and the limit is three. Rabban Shimon ben Gamliel sets the limit at four. A gap of three needs a beam only on the first view. The tanna of the baraita is taken as the second Rabban Shimon ben Gamliel. -/
namespace Talmud.GapBetweenBeams
open Catalog

def paragraph5 : List String := ["ת\"ר", "קורה", "היוצאה", "מכותל", "זה", "ואינה", "נוגעת", "בכותל", "זה", "וכן", "שתי", "קורות", "אחת", "יוצאה", "מכותל", "זה", "ואחת", "יוצאה", "מכותל", "זה", "ואינן", "נוגעות", "זו", "בזו", "פחות", "משלשה", "אין", "צריך", "להביא", "קורה", "אחרת", "שלשה", "צריך", "להביא", "קורה", "אחרת"]
def paragraph6 : List String := ["רבן", "שמעון", "בן", "גמליאל", "אומר", "פחות", "מד'", "אין", "צריך", "להביא", "קורה", "אחרת", "ארבע", "צריך", "להביא", "קורה", "אחרת"]

def words : List String := paragraph5 ++ paragraph6
abbrev needsBeam (gap limit : Nat) := decide (limit ≤ gap)

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 36).take 4 = ["רבן", "שמעון", "בן", "גמליאל"]) else
  false

theorem textualCase  :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 24).take 12 = ["פחות", "משלשה", "אין", "צריך", "להביא", "קורה", "אחרת", "שלשה", "צריך", "להביא", "קורה", "אחרת"]) ∧
    (needsBeam 2 3 = false ∧ needsBeam 3 3 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 48).take 5 = ["ארבע", "צריך", "להביא", "קורה", "אחרת"]) ∧
    (needsBeam 3 4 = false ∧ needsBeam 3 3 = true ∧ needsBeam 4 4 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GapBetweenBeams
