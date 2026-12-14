import VerifiedTalmud.Catalog
/-! 19a:13–15. Width is in handbreadths; unfit roofing less than three handbreadths does not invalidate a small sukka. The first flag marks unfit roofing rather than air, the second that it combines toward the minimum size. One may sleep under unfit roofing, which combines; air also combines but one may not sleep under it. -/
namespace Talmud.UnfitRoofingVersusAir
open Catalog

def paragraph13 : List String := ["רבי", "אושעיא", "אמר", "לא", "נצרכה", "אלא", "לסכך", "פסול", "פחות", "משלשה", "בסוכה", "קטנה", "ומאי", "יוצא", "יוצא", "מתורת", "סוכה"]
def paragraph14 : List String := ["מתקיף", "לה", "רב", "הושעיא", "לא", "יהא", "אלא", "אויר", "ואויר", "פחות", "משלשה", "טפחים", "בסוכה", "קטנה", "מי", "פסיל"]
def paragraph15 : List String := ["אמר", "ליה", "רבי", "אבא", "זה", "מצטרף", "וישנים", "תחתיו", "וזה", "מצטרף", "ואין", "ישנים", "תחתיו"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev invalidates (width limit : Nat) : Prop := limit ≤ width
abbrev sleepBeneath (isRoofing combines : Bool) := isRoofing && combines

def inPassage (p : Person) : Bool :=
  if p = «rabbi-oshaya» then decide ((words.drop 0).take 3 = ["רבי", "אושעיא", "אמר"]) else
  if p = «rav-hoshaya» then decide ((words.drop 17).take 4 = ["מתקיף", "לה", "רב", "הושעיא"]) else
  if p = «rabbi-abba» then decide ((words.drop 33).take 4 = ["אמר", "ליה", "רבי", "אבא"]) else
  false

theorem textualCase (w l : Nat) :
    (inPassage «rabbi-oshaya» = true ∧
     inPassage «rav-hoshaya» = true ∧
     inPassage «rabbi-abba» = true ∧
     (words.drop 6).take 6 = ["לסכך", "פסול", "פחות", "משלשה", "בסוכה", "קטנה"]) ∧
    (l = 3 → w < 3 → ¬ invalidates w l) := by
  refine ⟨by decide, ?_⟩
  unfold invalidates
  omega

theorem consequence (c : Bool) :
    (inPassage «rabbi-oshaya» = true ∧
     inPassage «rav-hoshaya» = true ∧
     inPassage «rabbi-abba» = true ∧
     (words.drop 41).take 5 = ["וזה", "מצטרף", "ואין", "ישנים", "תחתיו"]) ∧
    (sleepBeneath true true = true ∧ sleepBeneath false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.UnfitRoofingVersusAir
