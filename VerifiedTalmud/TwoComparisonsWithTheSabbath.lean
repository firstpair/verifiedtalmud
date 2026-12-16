import VerifiedTalmud.Catalog
/-! 1:6:1. Food preparation distinguishes the festival. For intentional violation the mishna contrasts human jurisdiction on Sabbath with excision on the Day of Atonement. Treat topics outside the two specified differences as one residual class. Restrict the equivalence to the contrasts made here. -/
namespace Talmud.TwoComparisonsWithTheSabbath
open Catalog

def words : List String := ["משנה:", "אֵין", "בֵּין", "יוֹם", "טוֹב", "לַשַּׁבָּת", "אֶלָּא", "אוֹכֶל", "נֶפֶשׁ", "בִּלְבָד.", "אֵין", "בֵּין", "שַׁבָּת", "לְיוֹם", "הַכִּיפּוּרִים", "אֶלָּא", "שֶׁזֶּה", "זְדוֹנוֹ", "בִּידֵי", "אָדָם", "וְזֶה", "זְדוֹנוֹ", "בְּהִיכָּרֵת:"]

inductive Topic1115 where
  | food | deliberate | shared
  deriving DecidableEq
open Topic1115
abbrev festival1115 (t : Topic1115) := t = food
abbrev atonement1115 (t : Topic1115) := t = deliberate

theorem textualCase (t : Topic1115) :
    ((words.drop 1).take 9 = ["אֵין", "בֵּין", "יוֹם", "טוֹב", "לַשַּׁבָּת", "אֶלָּא", "אוֹכֶל", "נֶפֶשׁ", "בִּלְבָד."] ∧
     (words.drop 10).take 13 = ["אֵין", "בֵּין", "שַׁבָּת", "לְיוֹם", "הַכִּיפּוּרִים", "אֶלָּא", "שֶׁזֶּה", "זְדוֹנוֹ", "בִּידֵי", "אָדָם", "וְזֶה", "זְדוֹנוֹ", "בְּהִיכָּרֵת:"]) ∧
    (¬ (festival1115 t ∧ atonement1115 t)) := by
  refine ⟨by decide, ?_⟩
  cases t <;> simp [festival1115, atonement1115]

theorem consequence (t : Topic1115) :
    ((words.drop 1).take 9 = ["אֵין", "בֵּין", "יוֹם", "טוֹב", "לַשַּׁבָּת", "אֶלָּא", "אוֹכֶל", "נֶפֶשׁ", "בִּלְבָד."] ∧
     (words.drop 10).take 13 = ["אֵין", "בֵּין", "שַׁבָּת", "לְיוֹם", "הַכִּיפּוּרִים", "אֶלָּא", "שֶׁזֶּה", "זְדוֹנוֹ", "בִּידֵי", "אָדָם", "וְזֶה", "זְדוֹנוֹ", "בְּהִיכָּרֵת:"]) ∧
    ((¬ festival1115 t ∧ ¬ atonement1115 t) ↔ t = shared) := by
  refine ⟨by decide, ?_⟩
  cases t <;> simp [festival1115, atonement1115]

end Talmud.TwoComparisonsWithTheSabbath
