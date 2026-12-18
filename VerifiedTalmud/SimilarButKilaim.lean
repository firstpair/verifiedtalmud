import VerifiedTalmud.Catalog
/-! 1:6:1. Seven pairs, starting with wolf and dog. Still kilaim. -/
namespace Talmud.SimilarButKilaim
open Catalog

def words : List String := ["משנה:", "הַזְּאֵב", "וְהַכֶּלֶב", "כֶּלֶב", "הַכּוּפְרִי", "וְהַשּׁוּעַל", "וְהָעִזִּים", "וְהַצְּבָאִים", "הַיְּעֵילִים", "וְהָרְחֵלִים", "הַסּוּס", "וְהַפֶּרֶד", "הַפֶּרֶד", "וְהַחֲמוֹר", "הַחֲמוֹר", "וְהָעֲרוֹד", "אַף", "עַל", "פִּי", "שֶׁדּוֹמִין", "זֶה", "לְזֶה", "כִּלְאַיִם", "זֶה", "בְזֶה."]

abbrev pairs2814 : List (String × String) := [("wolf","dog"),("rural dog","fox"),("goat","deer"),("mountain goat","sheep"),("horse","mule"),("mule","donkey"),("donkey","wild donkey")]

theorem textualCase  :
    ((words.drop 1).take 5 = ["הַזְּאֵב", "וְהַכֶּלֶב", "כֶּלֶב", "הַכּוּפְרִי", "וְהַשּׁוּעַל"]) ∧
    (pairs2814.head? = some ("wolf","dog")) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 16).take 9 = ["אַף", "עַל", "פִּי", "שֶׁדּוֹמִין", "זֶה", "לְזֶה", "כִּלְאַיִם", "זֶה", "בְזֶה."]) ∧
    (pairs2814.length = 7) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SimilarButKilaim
