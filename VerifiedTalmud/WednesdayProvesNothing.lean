import VerifiedTalmud.Catalog
/-! 1:1:10. The first flag marks witnesses that she went out in a bridal veil, the second a Wednesday wedding. The witnesses suffice. Rebbi Eleazar, written רבי לעזר, is left unnamed because several sages share the name. Since the day of the week is not mentioned, a wedding on another day proves as much. -/
namespace Talmud.WednesdayProvesNothing
open Catalog

def words : List String := ["עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "לָעְזָר", "בּוֹגֶרֶת", "אֵימָתַי", "הִיא", "נִישֵּׂאת.", "בְּתוּלָה", "מִן", "הַנִּישּׂוּאִין", "אֵימָתַי", "הִיא", "נִישֵּׂאת.", "מוּכַּת", "עֵץ", "כְּרִבִּי", "מֵאִיר", "אֵימָתַי", "הִיא", "נִישֵּׂאת.", "נִישְׁמְעִינָהּ", "מִן", "הָדָא.", "אִם", "יֵשׁ", "עֵדִים", "שֶׁיָּצָאת", "בְּהִינוּמָא.", "וְלָא", "אִדְכַּר", "רְבִיעִי.", "הָדָא", "אָמְרָה", "דְלֵית", "רְבִיעִי", "כְּלוּם."]

abbrev virginProved (witnessesToHinuma wednesday : Bool) : Bool := witnessesToHinuma

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 14).take 4 = ["מוּכַּת", "עֵץ", "כְּרִבִּי", "מֵאִיר"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 24).take 5 = ["אִם", "יֵשׁ", "עֵדִים", "שֶׁיָּצָאת", "בְּהִינוּמָא."]) ∧
    (virginProved true w = true ∧ virginProved false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 32).take 5 = ["הָדָא", "אָמְרָה", "דְלֵית", "רְבִיעִי", "כְּלוּם."]) ∧
    (virginProved true true = virginProved true false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WednesdayProvesNothing
