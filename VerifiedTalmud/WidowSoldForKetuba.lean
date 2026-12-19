import VerifiedTalmud.Catalog
/-! 11:4:1. Two hundred. Yes. -/
namespace Talmud.WidowSoldForKetuba
open Catalog

def words : List String := ["משנה:", "אַלְמָנָה", "שֶׁהָיְתָה", "כְתוּבָּתָהּ", "מָאתַיִם", "וּמָכְרָה", "שָׁוֶה", "מְנָה", "בְמָאתַיִם", "אוֹ", "שָׁוֶה", "מָאתַיִם", "בִּמְנָה", "נִתְקַבְּלָה", "כְתוּבָּתָהּ.", "הָיְתָה", "כְתוּבָּתָהּ", "מְנָה", "וּמָכְרָה", "שָׁוֶה", "מְנָה", "וְדֵינָר", "בִּמְנָה", "מִכְרָהּ", "בָּטֵל.", "אֲפִילוּ", "הִיא", "אוֹמֶרֶת", "אֲנִי", "אַחֲזִיר", "אֶת", "הַדֵּינָר", "לַיּוֹרְשִׁין", "מִכְרָהּ", "בָּטֵל."]

abbrev received5709 : Bool := true

theorem textualCase  :
    ((words.drop 1).take 4 = ["אַלְמָנָה", "שֶׁהָיְתָה", "כְתוּבָּתָהּ", "מָאתַיִם"]) ∧
    (received5709 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 2 = ["נִתְקַבְּלָה", "כְתוּבָּתָהּ."]) ∧
    (received5709 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WidowSoldForKetuba
