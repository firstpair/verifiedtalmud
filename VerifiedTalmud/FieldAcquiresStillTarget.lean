import VerifiedTalmud.Catalog
/-! 1:4:1. The one who took hold acquires. The flag says whether it can flee; nothing said. -/
namespace Talmud.FieldAcquiresStillTarget
open Catalog

def words : List String := ["משנה:", "רָאָה", "אֶת", "הַמְּצִיאָה", "וְנָפַל", "עָלֶיהָ", "וּבָא", "אַחֵר", "וְהֶחֱזִיק", "בָּהּ", "זֶה", "שֶׁהֶחֱזִיק", "בָּהּ", "זָכָה", "בָהּ.", "רָאָה", "אוֹתָן", "רָצִין", "אַחַר", "מְצִיאָה", "אַחַר", "צְבִי", "שָׁבוּר", "אַחַר", "גּוֹזָלוֹת", "שֶׁלֹּא", "פֵירֵיחוּ", "וְאָמַר", "זָכָת", "לִי", "שָׂדִי", "זָכָת", "לוֹ.", "הָיָה", "צְבִי", "רָץ", "כְּדַרְכּוֹ", "אוֹ", "שֶׁהָיוּ", "גוֹזָלוֹת", "מִפְרִיחִין", "וְאָמַר", "זָכָת", "לִי", "שָׂדִי", "לֹא", "אָמַר", "כְּלוּם."]

abbrev acquires3900 (canFlee : Bool) : Bool := !canFlee

theorem textualCase  :
    ((words.drop 1).take 14 = ["רָאָה", "אֶת", "הַמְּצִיאָה", "וְנָפַל", "עָלֶיהָ", "וּבָא", "אַחֵר", "וְהֶחֱזִיק", "בָּהּ", "זֶה", "שֶׁהֶחֱזִיק", "בָּהּ", "זָכָה", "בָהּ."]) ∧
    (acquires3900 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 33).take 4 = ["הָיָה", "צְבִי", "רָץ", "כְּדַרְכּוֹ"]) ∧
    (acquires3900 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FieldAcquiresStillTarget
