import VerifiedTalmud.Catalog
/-! 6:9:9. The child repeats the same word for alone with paired verbs of entering and leaving. The narrative restricts the incident to this alone and immediately reports fulfillment. The statement concerns this story only. -/
namespace Talmud.BarKapparaAndTheChildsRecitation
open Catalog

def words : List String := ["בַּר", "קַפָּרָא", "הֲוָה", "אִיעֲלַל", "לַחֲדָא", "קִרְיָיא.", "מִי", "עֲלַל", "נִכְשַׁל", "בְּאֶצְבָּעוֹ.", "עָאַל", "וּשְׁמַע", "קָלֵיהּ", "דְּטַלְיָיא", "קְרֵי.", "אִם", "בְּגַפּוֹ", "יָבֹא", "בְּגַפּוֹ", "יֵצֵא.", "אָמַר.", "דּוֹמֶה", "שֶׁלֹּא", "עָלַת", "בְּיָדִי", "אֶלָּא", "הַטָּחָה", "זוֹ", "בִלְבַד.", "וְכֵן", "הֲוָות", "לֵיהּ."]

abbrev recitation425 := (words.drop 15).take 5

def inPassage (p : Person) : Bool :=
  if p = «bar-kappara» then decide ((words.drop 0).take 2 = ["בַּר", "קַפָּרָא"]) else
  false

theorem textualCase  :
    (inPassage «bar-kappara» = true ∧
     (words.drop 15).take 5 = ["אִם", "בְּגַפּוֹ", "יָבֹא", "בְּגַפּוֹ", "יֵצֵא."]) ∧
    (recitation425[1]? = some "בְּגַפּוֹ" ∧ recitation425[3]? = recitation425[1]? ∧ recitation425[2]? ≠ recitation425[4]?) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «bar-kappara» = true ∧
     (words.drop 25).take 7 = ["אֶלָּא", "הַטָּחָה", "זוֹ", "בִלְבַד.", "וְכֵן", "הֲוָות", "לֵיהּ."]) ∧
    (words.drop 25 = ["אֶלָּא","הַטָּחָה","זוֹ","בִלְבַד.","וְכֵן","הֲוָות","לֵיהּ."]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BarKapparaAndTheChildsRecitation
