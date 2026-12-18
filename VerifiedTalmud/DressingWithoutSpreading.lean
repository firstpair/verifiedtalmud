import VerifiedTalmud.Catalog
/-! 10:11:3. The flag says whether he wipes the dressing itself. Uncover part and wipe the wound. -/
namespace Talmud.DressingWithoutSpreading
open Catalog

def words : List String := ["תַּנֵּי.", "לֹא", "יְקַנֵּחַ", "אָדָם", "אֶת", "הָאִיסְפְּלָנִית", "שֶׁלֹּא", "יָבוֹא", "לִידֵי", "מֵירוּחַ.", "וְהַמְמָרֵחַ", "בַּשַּׁבָּת", "חַיָיב", "חַטָּאת.", "וְהָתַנֵּי.", "הֶחֱלִיקָה", "מִמַּטָּן", "מַחֲזִירָהּ", "מִלְּמַעֲלָן.", "הֶחֱלִיקָה", "מִלְּמַעֲלָה", "מַחֲזִירָהּ", "מִלְּמַטָּה.", "מְגַלֶּה", "מִקְצַת", "אִיסְפְּלָנִית", "מִיכָּן", "וּמְקַנֵּחַ", "הַמַּכָּה", "מִיכָּן.", "וּמְגַלֶּה", "מִקְצַת", "אִסְפְּלָנִית", "מִיכָּן", "וּמְקַנֵּחַ", "הַמַּכָּה", "מִיכָּן.", "אֲבָל", "לֹא", "יְקַנֵּחַ", "אֶת", "הָאִיסְפְּלָנִית", "שֶׁלֹּא", "יָבוֹא", "לִידֵי", "מֵירוּחַ.", "וְהַמְמָרֵחַ", "בַּשַּׁבָּת", "חַיָיב", "חַטָּאת."]

abbrev mayWipe3137 (dressing : Bool) : Bool := !dressing

theorem textualCase  :
    ((words.drop 1).take 9 = ["לֹא", "יְקַנֵּחַ", "אָדָם", "אֶת", "הָאִיסְפְּלָנִית", "שֶׁלֹּא", "יָבוֹא", "לִידֵי", "מֵירוּחַ."]) ∧
    (mayWipe3137 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 23).take 7 = ["מְגַלֶּה", "מִקְצַת", "אִיסְפְּלָנִית", "מִיכָּן", "וּמְקַנֵּחַ", "הַמַּכָּה", "מִיכָּן."]) ∧
    (mayWipe3137 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DressingWithoutSpreading
