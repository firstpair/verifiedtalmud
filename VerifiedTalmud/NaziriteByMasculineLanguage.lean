import VerifiedTalmud.Catalog
/-! 2:2:3. The flag marks masculine wording. Rebbi Yose says naziriteship is only ever named in masculine language. Taken to be rabbi-yose-b-zevida, the Amora, by the project’s convention. “Or a woman who vows”: the woman is included under the masculine term nazir. -/
namespace Talmud.NaziriteByMasculineLanguage
open Catalog

def words : List String := ["אִישׁ", "מָהוּ", "לְהַתְפִּישׂ", "לוֹ", "נְזִירוּת", "בִּלְשׁוֹן", "אִשָּׁה.", "תַּמָּן", "אָמְרִין.", "הָא", "נְזִירָה", "אִי", "עֲבַר.", "אִשָּׁה", "מָהוּ", "לְהַתְפִּישׂ", "לָהּ", "נְזִירוּת", "בִּלְשׁוֹן", "אִישׁ.", "אָמַר", "רִבִּי", "יוֹסֵי.", "כָּל", "עַצְמוֹ", "אֵינוֹ", "קָרוּי", "נְזִירוּת", "אֶלָּא", "בִּלְשׁוֹן", "אִישׁ.", "אוֹ", "אִשָּׁה", "כִּי", "יַפְלִיא", "לִנְדּוֹר", "נֶדֶר."]

abbrev bindingTerm (masculineForm isWoman : Bool) : Bool := masculineForm

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 20).take 3 = ["אָמַר", "רִבִּי", "יוֹסֵי."]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 23).take 8 = ["כָּל", "עַצְמוֹ", "אֵינוֹ", "קָרוּי", "נְזִירוּת", "אֶלָּא", "בִּלְשׁוֹן", "אִישׁ."]) ∧
    (bindingTerm true w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence  :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 31).take 4 = ["אוֹ", "אִשָּׁה", "כִּי", "יַפְלִיא"]) ∧
    (bindingTerm true true = true ∧ bindingTerm false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NaziriteByMasculineLanguage
