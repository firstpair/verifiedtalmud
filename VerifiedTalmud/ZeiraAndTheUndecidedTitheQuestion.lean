import VerifiedTalmud.Catalog
/-! 5:2:19. Rabbi Zeira reports the appeal to practice where the ruling is uncertain. In a model giving a settled decision priority, reversing public practice changes the answer exactly when no decision has been settled. Observed practice and the comparison with second tithe both yield no additional tithe. Under the priority convention the only way to depart from that result is a settled affirmative ruling. -/
namespace Talmud.ZeiraAndTheUndecidedTitheQuestion
open Catalog

def words : List String := ["רִבִּי", "יִרְמְיָה", "בָּעֵא", "קוֹמֵי", "רִבִּי", "זְעִירָא", "כְּדִבְרֵי", "מִי", "שֶׁהוּא", "עוֹשֶׂה", "אוֹתוֹ", "כִּנְכָסָיו", "מַהוּ", "שֶׁיְּהֵא", "חַיָיב", "בְּמַעְשְׂרוֹת.", "אָמַר", "לֵיהּ", "כַּיי", "דְּאָמַר", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי", "דְּאָמַר", "רִבִּי", "אָבִין", "בְּשֵׁם", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי", "לֹא", "סוֹף", "דָּבָר", "הֲלָכָה", "זוּ", "אֶלָּא", "כָּל", "הֲלָכָה", "שֶׁהִיא", "רוֹפֶפֶת", "בְּבֵית", "דִּין", "וְאֵין", "אַתְּ", "יוֹדֵעַ", "מַה", "טִיבָהּ", "צֵא", "וּרְאֵה", "הֵיאַךְ", "הַצִּיבּוּר", "נוֹהֵג", "וּנְהוֹג.", "וַאֲנָן", "חָמִיָין", "צִיבּוּרָא", "דְּלָא", "מַפְרִשִׁין.", "אָמַר", "רִבִּי", "מָנָא", "אִילּוּ", "אָמַר", "כְּבֵית", "שַׁמַּי", "וְיֵשׁ", "צִיבּוּר", "כְּבֵית", "שַׁמַּי.", "אָמַר", "רִבִּי", "אָבִין", "כְּלוּם", "לָמַדְנוּ", "נֶטַע", "רְבָעִי", "אֶלָּא", "מִמַּעֲשֵׂר", "שֵׁינִי", "כְּמָה", "דְּתֵימַר", "אֵין", "מַעֲשֵׂר", "שֵׁינִי", "חַיָיב", "בְּמַעְשְׂרוֹת.", "וְדִכְוָותָהּ", "אֵין", "נֶטַע", "רְבָעִי", "חַיָיב", "בְּמַעְשְׂרוֹת."]

def consult (settled : Option Bool) (custom : Bool) := settled.getD custom

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 0).take 2 = ["רִבִּי", "יִרְמְיָה"]) else
  if p = «rav-zera» then decide ((words.drop 4).take 2 = ["רִבִּי", "זְעִירָא"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 20).take 4 = ["רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי"]) else
  false

theorem textualCase (r : Option Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 38).take 6 = ["כָּל", "הֲלָכָה", "שֶׁהִיא", "רוֹפֶפֶת", "בְּבֵית", "דִּין"] ∧
     (words.drop 49).take 6 = ["צֵא", "וּרְאֵה", "הֵיאַךְ", "הַצִּיבּוּר", "נוֹהֵג", "וּנְהוֹג."]) ∧
    (consult r true ≠ consult r false ↔ r = none) := by
  refine ⟨by decide, ?_⟩
  cases r <;> simp [consult]

theorem consequence (r : Option Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 55).take 5 = ["וַאֲנָן", "חָמִיָין", "צִיבּוּרָא", "דְּלָא", "מַפְרִשִׁין."] ∧
     (words.drop 89).take 5 = ["אֵין", "נֶטַע", "רְבָעִי", "חַיָיב", "בְּמַעְשְׂרוֹת."]) ∧
    (consult r false = false ↔ r ≠ some true) := by
  refine ⟨by decide, ?_⟩
  cases r with
  | none => decide
  | some a => cases a <;> decide

end Talmud.ZeiraAndTheUndecidedTitheQuestion
