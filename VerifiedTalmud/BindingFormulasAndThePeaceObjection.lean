import VerifiedTalmud.Catalog
/-! 1:1:5. In Rabbi Yose’s challenge to Rabbi Yirmeya, treating peace as the sole common permission condition cannot reproduce the listed opposition between vows and oaths. If a common peace concern is supplemented by a separate obstacle for each category, reproducing the closing distinction requires the concern to hold and an obstacle on the vow side alone. This does not decide the original dispute over lashes. -/
namespace Talmud.BindingFormulasAndThePeaceObjection
open Catalog

def words : List String := ["רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא", "אָמַר.", "אִיתְפַּלְּגוֹן", "רִבִּי", "יוֹחָנָן", "וְרִבִּי", "אֶלְעָזָר.", "דְּרִבִּי", "יוֹחָנָן", "אָמַר.", "לוֹקִין", "עַל", "הָאִיסָּרוֹת.", "וְרִבִּי", "אֶלְעָזָר", "אָמַר.", "אֵין", "לוֹקִין.", "אָמַר", "רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא.", "כָּךְ", "מֵשִׁיב", "רִבִּי", "יוֹחָנָן", "אֶת", "רִבִּי", "אֶלְעָזָר.", "עַל", "דַּעְתָּךְ", "דְּאַתְּ", "אָמַר.", "אֵין", "לוֹקִין", "עַל", "הָאִיסָּרוֹת.", "וְהָא", "תַנִּינָן.", "הַמּוּדָר", "הַנָּיָיה", "מֵחֲבֵירוֹ", "וְנִכְנַס", "לְבַקְּרוֹ.", "לֹא", "יִכָּנֵס.", "אָמַר", "רִבִּי", "יִרְמְיָה.", "שַׁנְיָיה", "הִיא", "תַמָּן", "מִפְּנֵי", "דַרְכֵי", "שָׁלוֹם.", "רִבִּי", "יוֹסֵי", "בָּעֵי.", "אִם", "מִפְּנֵי", "דַרְכֵי", "שָׁלוֹם", "אֲפִילוּ", "בִשְׁבוּעוֹת", "יְהֵא", "מוּתָּר.", "וְתַנִּינָן.", "נְדָרִים", "אָסִיר", "וּשְׁבוּעוֹת", "מוּתָּר."]

def solelyPeace (peace : Bool) := (peace, peace)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 8).take 2 = ["וְרִבִּי", "אֶלְעָזָר."]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 51).take 2 = ["רִבִּי", "יִרְמְיָה."]) else
  false

theorem textualCase (peace : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 56).take 3 = ["מִפְּנֵי", "דַרְכֵי", "שָׁלוֹם."] ∧
     (words.drop 62).take 8 = ["אִם", "מִפְּנֵי", "דַרְכֵי", "שָׁלוֹם", "אֲפִילוּ", "בִשְׁבוּעוֹת", "יְהֵא", "מוּתָּר."]) ∧
    (solelyPeace peace ≠ (false,true)) := by
  refine ⟨by decide, ?_⟩
  cases peace <;> decide

theorem consequence (peace vowBlock oathBlock : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 13).take 3 = ["לוֹקִין", "עַל", "הָאִיסָּרוֹת."] ∧
     (words.drop 19).take 2 = ["אֵין", "לוֹקִין."] ∧
     (words.drop 71).take 4 = ["נְדָרִים", "אָסִיר", "וּשְׁבוּעוֹת", "מוּתָּר."]) ∧
    (((peace && !vowBlock, peace && !oathBlock) = (false,true)) ↔ peace = true ∧ vowBlock = true ∧ oathBlock = false) := by
  refine ⟨by decide, ?_⟩
  cases peace <;> cases vowBlock <;> cases oathBlock <;> decide

end Talmud.BindingFormulasAndThePeaceObjection
