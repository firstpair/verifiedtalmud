import VerifiedTalmud.Catalog
/-! 2:7:1. Three. The helmeted kid on Passover night. -/
namespace Talmud.ThreeLeniencies
open Catalog

def words : List String := ["משנה:", "אַף", "הוּא", "אָמַר", "שְׁלֹשָׁה", "דְבָרִים", "לְהָקֵל.", "מְכַבְּדִין", "בֵּין", "הַמִּיטּוֹת", "וּמַנִּיחִין", "אֶת", "הַמֻּגְמָר", "בְּיוֹם", "טוֹב", "וְעוֹשִׂין", "גְּדִי", "מְקוּלָּס", "בְּלֵילֵי", "פְסָחִים", "וַחֲכָמִים", "אוֹסְרִין:"]

abbrev leniencies2806 : List String := ["sweeping","incense","helmeted kid"]

theorem textualCase  :
    ((words.drop 1).take 6 = ["אַף", "הוּא", "אָמַר", "שְׁלֹשָׁה", "דְבָרִים", "לְהָקֵל."]) ∧
    (leniencies2806.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 7 = ["וְעוֹשִׂין", "גְּדִי", "מְקוּלָּס", "בְּלֵילֵי", "פְסָחִים", "וַחֲכָמִים", "אוֹסְרִין:"]) ∧
    (leniencies2806.getLast? = some "helmeted kid") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeLeniencies
