import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 3:3:13. The first flag marks use for drinking, the second for bathing. They asked why it is permitted to drink but forbidden to bathe. The first flag marks something everyone uses, the second the need of a few. Only what is used by every person may be made, so drinking is permitted and bathing not. -/
namespace Talmud.WarmSpringsForDrinkingNotBathing
open Catalog

def words : List String := ["חַד", "פִילוֹסֹפִיוֹס", "שָׁאַל", "לְבַר", "קַפָּרָא.", "אַבְלָּט", "שָׁאַל", "לְלֵוִי", "סָרִיסָא.", "מוּתָּר", "לִשְׁתּוֹת", "וְאָסוּר", "לִרְחוֹץ.", "אָמַר", "לֵיהּ.", "אִם", "תִּרְאֶה", "סָרִיס", "מְחַבֵּק", "עִם", "אִשְׁתְּךָ", "שֶׁמָּא", "אֵינוֹ", "רַע", "לָךְ.", "אָמַר", "לֵיהּ", "אִין.", "אָמַר", "לֵיהּ.", "וּמָכִי", "הוּא", "לָהּ", "כְּלוּם.", "אָמַר", "לוֹ.", "שֶׁלֹּא", "תִתְפָּרֵץ.", "אָמַר", "לֵיהּ.", "וְהָכָא", "שֶׁלֹּא", "יִתְפָּרְצוּ", "כֵּיוָן", "שֶׁיָּצָא", "אָמְרוּ", "לוֹ", "תַלְמִידָיו.", "רִבִּי.", "לָזֶה", "דָּחִיתָה", "בְּקָנֶה.", "לָנוּ", "מָה", "אַתְּ", "מֵשִׁיב.", "אָמַר", "לוֹ.", "וַהֲלֹא", "כְּבָר", "נֶאֱמַר", "אַךְ", "אֲשֶׁר", "יֵאָכֵל", "לְכָל", "נֶפֶשׁ", "הוּא", "לְבַדּוֹ", "יֵעָשֶׂה", "לָכֶם."]

abbrev allowed (forDrinking forBathing : Bool) : Bool := forDrinking && !forBathing
abbrev permittedOnFestival (eatenByAll needOfFew : Bool) : Bool := eatenByAll

def inPassage (p : Person) : Bool :=
  if p = «bar-kappara» then decide ((words.drop 3).take 2 = ["לְבַר", "קַפָּרָא."]) else
  if p = «ablet» then decide ((words.drop 5).take 1 = ["אַבְלָּט"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «bar-kappara» = true ∧
     inPassage «ablet» = true ∧
     (words.drop 9).take 3 = ["מוּתָּר", "לִשְׁתּוֹת", "וְאָסוּר"]) ∧
    (allowed true b = !b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (e : Bool) :
    (inPassage «bar-kappara» = true ∧
     inPassage «ablet» = true ∧
     (words.drop 61).take 5 = ["אַךְ", "אֲשֶׁר", "יֵאָכֵל", "לְכָל", "נֶפֶשׁ"]) ∧
    (permittedOnFestival e true = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.WarmSpringsForDrinkingNotBathing
