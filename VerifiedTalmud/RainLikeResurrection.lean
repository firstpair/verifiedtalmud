import VerifiedTalmud.Catalog
/-! 5:2:2. Just as the resurrection brings life to the world, so does rain; each alone brings life. Hosea 6:2: after two days, on the third day He will raise us up; the verse goes on to the morning dew and rain. -/
namespace Talmud.RainLikeResurrection
open Catalog

def words : List String := ["הלכה:", "כְּשֵׁם", "שֶׁתְּחִיַית", "הַמֵּתִים", "חַיִּים", "לָעוֹלָם", "כַּךְ", "יְרִידַת", "גְּשָׁמִים", "חַיִּים", "לָעוֹלָם.", "רִבִּי", "חִיָיא", "בַּר", "אַבָּא", "שָׁמַע", "לָהּ", "מִן", "הֲדָא", "יְחַיֵּינוּ", "מִיּוֹמָיִם", "בַּיּוֹם", "הַשְּׁלִישִׁי", "יְקַיְּמֶנּוּ", "וְנִחְיֶה", "לְפָנָיו.", "נֵדְעָה", "נִרְדְּפָה", "לָדַעַת", "אֶת", "יי", "כְּשַׁחַר", "נָכוֹן", "מוֹצָאוֹ."]

abbrev bringsLife (resurrection rain : Bool) : Bool := resurrection || rain
abbrev raisedOnDay : Nat := 2 + 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 12).take 3 = ["חִיָיא", "בַּר", "אַבָּא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 1).take 5 = ["כְּשֵׁם", "שֶׁתְּחִיַית", "הַמֵּתִים", "חַיִּים", "לָעוֹלָם"]) ∧
    (bringsLife true false = true ∧ bringsLife false true = true ∧ bringsLife false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 19).take 5 = ["יְחַיֵּינוּ", "מִיּוֹמָיִם", "בַּיּוֹם", "הַשְּׁלִישִׁי", "יְקַיְּמֶנּוּ"]) ∧
    (raisedOnDay = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RainLikeResurrection
