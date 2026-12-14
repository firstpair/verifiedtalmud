import VerifiedTalmud.Catalog
/-! 6:3:6. The first flag says he could put the place in order; the second, from Rabbi Mattaniah’s comment, that the innkeeper was a gentile. Otherwise he spread his staff, sandals and wallet in different places. Only with a gentile innkeeper; a Jewish innkeeper is not suspected of carrying. -/
namespace Talmud.SpreadingBelongingsAtTheInn
open Catalog

def words : List String := ["רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא", "כַּד", "הֲוָה", "נְפַק", "לְאַכְסַנְיָיא.", "אִין", "הֲוָה", "מַשְׁכַּח", "מֵיעֲבֵד", "תַקָּנָה", "הֲוָה", "עֲבַד.", "וְאִין", "לָא.", "מְבַדֵּר", "מָנוֹי.", "יְהַב", "חוּטְרָא", "הָכָא.", "סַנְדְּלָא", "הַכַַא.", "דִּייסְיקִיָּא", "הָכָא.", "אָמַר", "רִבִּי", "מַתַּנְיָה.", "הָדָא", "דְּתֵימַר", "בְּשֶׁהָיָה", "פוּנְדָּקִי", "גּוֹי.", "אֲבָל", "אִם", "הָיָה", "פוּנְדָּקִי", "יִשְׂרָאֵל", "אֵינוֹ", "חָשׁוּד", "לְטַלְטֵל."]

abbrev spreadsBelongings (couldArrange gentileKeeper : Bool) := !couldArrange && gentileKeeper

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yaakov-b-acha» then decide ((words.drop 0).take 4 = ["רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא"]) else
  if p = «rebbi-mattaniah» then decide ((words.drop 26).take 3 = ["אָמַר", "רִבִּי", "מַתַּנְיָה."]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbi-yaakov-b-acha» = true ∧
     inPassage «rebbi-mattaniah» = true ∧
     (words.drop 8).take 7 = ["אִין", "הֲוָה", "מַשְׁכַּח", "מֵיעֲבֵד", "תַקָּנָה", "הֲוָה", "עֲבַד."]) ∧
    (spreadsBelongings true g = false ∧ spreadsBelongings false true = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-yaakov-b-acha» = true ∧
     inPassage «rebbi-mattaniah» = true ∧
     (words.drop 34).take 8 = ["אֲבָל", "אִם", "הָיָה", "פוּנְדָּקִי", "יִשְׂרָאֵל", "אֵינוֹ", "חָשׁוּד", "לְטַלְטֵל."]) ∧
    (spreadsBelongings c false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.SpreadingBelongingsAtTheInn
