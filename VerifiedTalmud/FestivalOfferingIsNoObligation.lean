import VerifiedTalmud.Catalog
/-! 70a:1–2. The first flag marks an obligatory offering, the second that the day is Shabbat. An obligation would come even on Shabbat; this offering does not, so it is not an obligation. The first flag marks the festival peace offering, the second that it is brought with the Paschal lamb. It is eaten first so that the lamb is eaten when one is sated. -/
namespace Talmud.FestivalOfferingIsNoObligation
open Catalog

def paragraph1 : List String := ["לאו", "חובה", "היא", "דאי", "סלקא", "דעתך", "חובה", "היא", "תיתי", "בשבת", "ותיתי", "במרובה", "ותיתי", "בטומאה"]
def paragraph2 : List String := ["ובמועט", "מיהו", "מ\"ט", "אתיא", "כדתניא", "חגיגה", "הבאה", "עם", "הפסח", "נאכלת", "תחילה", "כדי", "שיהא", "פסח", "נאכל", "על", "השבע:"]

def words : List String := paragraph1 ++ paragraph2
abbrev comesOnShabbat (obligation shabbat : Bool) : Bool := obligation || !shabbat
abbrev eatenFirst (festivalOffering withPesach : Bool) : Bool := festivalOffering && withPesach

theorem textualCase (s : Bool) :
    ((words.drop 3).take 7 = ["דאי", "סלקא", "דעתך", "חובה", "היא", "תיתי", "בשבת"]) ∧
    (comesOnShabbat false s = !s ∧ comesOnShabbat true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (w : Bool) :
    ((words.drop 23).take 6 = ["נאכלת", "תחילה", "כדי", "שיהא", "פסח", "נאכל"]) ∧
    (eatenFirst true w = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.FestivalOfferingIsNoObligation
