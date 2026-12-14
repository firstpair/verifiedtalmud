import VerifiedTalmud.Catalog
/-! 3:4:6–7. A true flag means the immersion is required before returning to ordinary activity. This models only the reason reported in the paragraph. Compare two passers-by by whether they are morning immersers. The identification of this Rabbi Ḥanina with bar Ḥama is an editorial judgment. -/
namespace Talmud.MorningImmersersRebuke
open Catalog

def paragraph6 : List String := ["אָמַר", "רִבִּי", "יַעֲקֹב", "בַּר", "אָבוּן", "כָּל", "עַצְמָן", "לֹא", "הִתְקִינוּ", "אֶת", "הַטְּבִילָה", "הַזֹּאת", "אֶלָּא", "שֶׁלֹֹּא", "יְהוּ", "יִשְׂרָאֵל", "כְּתַרְנְגוֹלִין", "הַלָּלוּ", "מְשַׁמֵּשׁ", "מִיטָּתוֹ", "וְעוֹלֶה", "וְיוֹרֵד", "וְאוֹכֵל."]
def paragraph7 : List String := ["רִבִּי", "חֲנִינָא", "הֲוָה", "עָבַר", "עַל", "תַּרְעֵי", "דֵימוֹסִין", "בִּקְרִיצְתָּא", "וַאֲמַר", "מַה", "טוֹבְלֵי", "שַׁחֲרִית", "עוֹשִׂין", "פֹּה", "יֵיזְלוּן", "וִיתַנּוּן.", "בְּהַהִיא", "דְצַפְרָא", "הֲוָה", "אֲמַר", "מַאן", "דְּאִית", "לֵיהּ", "עֲבִידָא", "יֵיזִיל", "וַעֲבַד."]

def words : List String := paragraph6 ++ paragraph7
abbrev likeRoosters (required : Bool) := !required
abbrev rebuked (immerses : Bool) := immerses

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 24).take 1 = ["חֲנִינָא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 13).take 5 = ["שֶׁלֹֹּא", "יְהוּ", "יִשְׂרָאֵל", "כְּתַרְנְגוֹלִין", "הַלָּלוּ"]) ∧
    (likeRoosters r = false ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 32).take 5 = ["מַה", "טוֹבְלֵי", "שַׁחֲרִית", "עוֹשִׂין", "פֹּה"]) ∧
    (rebuked a ≠ rebuked b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.MorningImmersersRebuke
