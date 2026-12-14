import VerifiedTalmud.Catalog
/-! 152a:7. Two legs and one staff, following the usual explanation of the image. Let o and n be the earlier and later perceived height or distance. -/
namespace Talmud.TwoBecameThree
open Catalog

def words : List String := ["א\"ל", "רבי", "לר'", "שמעון", "בן", "חלפתא", "מפני", "מה", "לא", "הקבלנו", "פניך", "ברגל", "כדרך", "שהקבילו", "אבותי", "לאבותיך", "א\"ל", "סלעים", "נעשו", "גבוהים", "קרובים", "נעשו", "רחוקים", "משתים", "נעשו", "שלש", "משים", "שלום", "בבית", "בטל:"]

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 1).take 1 = ["רבי"]) else
  if p = «shimon-b-chalafta» then decide ((words.drop 3).take 3 = ["שמעון", "בן", "חלפתא"]) else
  false

theorem textualCase (l s : Nat) :
    (inPassage «rabi» = true ∧
     inPassage «shimon-b-chalafta» = true ∧
     (words.drop 23).take 3 = ["משתים", "נעשו", "שלש"]) ∧
    (l = 2 → s = l + 1 → s = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (o n : Nat) :
    (inPassage «rabi» = true ∧
     inPassage «shimon-b-chalafta» = true ∧
     (words.drop 17).take 6 = ["סלעים", "נעשו", "גבוהים", "קרובים", "נעשו", "רחוקים"]) ∧
    (o < n → 0 < n - o) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TwoBecameThree
